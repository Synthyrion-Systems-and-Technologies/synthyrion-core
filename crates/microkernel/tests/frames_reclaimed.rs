// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT PHYSICAL FRAMES ARE **RECLAIMED AND REUSABLE** (ordered remainder item 2).
//! `SYNTHYRION_OS_BUILD_PLAN.md`, ordered remainder item 2.
//!
//! # The hole these close, as it was MEASURED at pristine HEAD `b0ba3dc1`
//!
//! `microkernel::Spaces` held a bare bump source — `next_frame: u64`, `saturating_add(FRAME_SIZE)` — so
//! every physical frame `MapMemory` handed out was gone for the rest of the boot. Nothing returned a
//! frame on `Unmap`, and nothing returned a collected tree's frames on `dispose`. Item 3 (address-space
//! teardown, landed the same day) made this *worse* rather than better: `dispose` now drops whole trees,
//! so frames were being leaked faster than before.
//!
//! A throwaway probe, run before a line of the fix was written and then deleted (`git status` carries no
//! residue):
//!
//! ```text
//! PROBE map1     : Ok(16384)
//! PROBE frame1   : Some(0x10000000)
//! PROBE unmap    : Ok(4096)
//! PROBE map2     : Ok(32768)
//! PROBE frame2   : Some(0x10001000)
//! PROBE REUSED?  : false   <-- the freed frame was LEAKED
//!
//! PROBE b1 frame : Some(0x10000000)
//! PROBE dispose  : true     (item 3 works: the tree went)
//! PROBE trees    : 0
//! PROBE b2 frame : Some(0x10001000)
//! PROBE REUSED?  : false   <-- the disposed box's frame was LEAKED too
//! ```
//!
//! and the same probe after:
//!
//! ```text
//! PROBE frame1   : Some(0x10000000)
//! PROBE unmap    : Ok(4096)
//! PROBE frame2   : Some(0x10000000)   <-- THE SAME PHYSICAL FRAME CAME BACK
//! PROBE b1 frame : Some(0x10000000)
//! PROBE dispose  : true
//! PROBE b2 frame : Some(0x10000000)   <-- and across a whole-box disposal too
//! ```
//!
//! # The property proven — BOTH HALVES, because either alone is satisfiable by a wrong implementation
//!
//! > **A frame released by `Unmap` or by `dispose` is returned to the allocator and is genuinely
//! > REUSABLE — the same physical frame comes back — while a LIVE box's frames are untouched.**
//!
//! The survivor half is not decoration. A "free" that returned **every** frame to the pool would satisfy
//! any count-based assertion: `frames_in_use()` would drop, `frames_free()` would rise, and a
//! reallocation would hand back a recognisable frame. It is caught only by asking whether a box that was
//! *not* disposed still resolves its pages to the same physical addresses. `F-4`, `F-5` and `F-9` are
//! that half, and the RED-when-neutered table in the plan records that the too-aggressive neuter is
//! caught by them and by nothing else.
//!
//! # Why tier 4 and not tier 5
//!
//! `synthyrion_verify::symbolic` is an interval interpreter over scalar `u64`. The domain here is a bitmap
//! allocator plus a map of page-table trees — set membership and identity, not arithmetic over an
//! interval. Forcing it into that shape returns `Unknown` dressed as coverage, which this tree has been
//! caught by before. These are written as closed enumerations with **disclosed tuple counts** instead.
//!
//! # WD-8.1 SHARED-FIXTURE AUDIT — counted BEFORE these proofs were written, not after
//!
//! Over the **13 proofs** in this file. **The denominator is 13, and it was 10 until the three reaping
//! proofs (`F-11`..`F-13`) were added** — the table below was re-counted against the finished file rather
//! than left at the figure it was first written with. A fixture audit whose denominator has drifted below
//! the population it describes is the silently-narrowed-denominator defect this tree keeps finding, and it
//! is no less one for appearing in the audit itself.
//!
//! | fixture | draws | fixture | draws |
//! |---|---|---|---|
//! | `kernel()` | 13 of 13 | `cap_res()` | 0 direct, **13 of 13 via `live_box()`** |
//! | `live_box()` | 13 of 13 | `os_rights()` | 0 direct, **13 of 13 via `live_box()`** |
//! | `place_in()` | 13 of 13 | `confined()` | 1 direct, **13 of 13 via `place_in()`** |
//! | `map()`/`unmap()` | 12 of 13 (`F-12` maps nothing, deliberately) | `map_cap()` | 0 direct, **12 of 13 via `map()`/`unmap()`** |
//! | `unmap()` | 3 of 13 | `unconfined()` | 2 of 13 |
//!
//! **What this fixture CANNOT produce — written down first, and each gap answered by a proof:**
//!
//! * **It cannot exhaust the arena.** `map()` maps whatever `len` it is given, but the arena is 65,536
//!   frames and no fixture call approaches that. The `alloc_frame() -> None` path therefore has no
//!   natural witness, and a failure path with no witness is a failure path nobody has checked — this is
//!   the same crate whose `MapMemory` was once `_ => Ok(0)`. `F-6` builds the oversized request
//!   explicitly and proves BOTH that it is refused AND that it leaves the arena exactly as it found it,
//!   which is the part a "return Invalid" without an unwind would get wrong.
//! * **It cannot put two tasks in one box.** `confined()` plus one `live_box()` is one task per box, so
//!   the fixture cannot express "task A unmaps a page task B still holds". `F-8` mints a second
//!   `Placement` from the same box on purpose — legal, because `placement()` takes `&self` — and proves
//!   a shared tree's frames are accounted once, not once per task.
//! * **It cannot distinguish "reclaimed" from "scrubbed".** `translate` reports whether a mapping
//!   exists, never what the frame holds, so every assertion available to the fixture is satisfied by an
//!   implementation that recycles frames still full of the previous holder's bytes. `F-10` uses
//!   `physical_frame_word` — a read that bypasses every page table — to look at reclaimed memory
//!   directly, which is the only way to tell a scrub at teardown from a scrub deferred until reuse.
//! * **It cannot produce colliding roots** (`fresh_root` only bumps upward), so `F-4` and `F-9` assert
//!   distinctness from the VALUES rather than trusting the fixture to have produced two boxes.
//! * Nothing here stubs the allocator, the address space, or the placement/disposal tokens — the things
//!   these proofs are about. `kernel()` uses a real `CapAuthority` built from a real secret.
//!
//! * **It cannot produce a task that outlives its box**, because `place_in()` always places into a box the
//!   proof then keeps alive. So the fixture cannot ask "was the dead box's task reaped, and ONLY that
//!   box's tasks?". `F-11` builds two boxes and asserts the survivor's task is untouched; `F-12` covers
//!   the case the fixture actively hides — a box that mapped nothing, whose tasks have no mapping to make
//!   them visible; `F-13` covers the parked/unconfined task at root `0`, which `unconfined()` is the only
//!   fixture able to mint and which only 2 of 13 proofs draw on.
//!
//! The audit predicted the shape of `F-6`, `F-8` and `F-10` in advance, and the re-count at 13 predicted
//! `F-12`'s gap. The direct evidence this fixture CAN express failure is the RED-when-neutered run
//! recorded in `SYNTHYRION_OS_BUILD_PLAN.md`: three separate neuters, 9 / 4 / 10 RED, with the naive and the
//! too-aggressive one caught by **disjoint** sets of proofs.

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::Kernel;
/// The frames every kernel reserves for its share table: a fresh kernel has this many frames in use before it has handed out one.
const TABLE: usize = microkernel::MODEL_KERNEL_OWN_FRAMES;
/// HEAP-UC 2a: a mapped legacy tree draws ONE record frame from the arena for its task's region records (HEAP-BORN-EXCEPTION: no donated supply) and keeps it until the tree is disposed. Every count below that was
/// taken while a tree is mapped carries one of these per mapped tree; a disposal returns it with the tree's data frames.
/// Arena frames ONE legacy tree costs at its first map (F28d unit A: the tree lives in the table window, its tables charged to the arena like a donated tree's): a root table, a PDPT, a PD and a PT, plus the one spare
/// supply frame the mapping record takes, each with its sidecar -- `TABLE_COST_FRAMES (2) * (1 + 3 + 1) = 10`. MEASURED on the first run of this file with the model arena on the window (21 in use where the baseline is
/// 10 and one data frame is taken). Before unit A a heap-born tree cost ONE arena frame (its record frame; its tables were on the heap).
const REC: usize = 2 * (1 + 3 + 1);

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.frames.test.001synt.microkernel.frames.test.001")
}

fn cap_res() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// Rights-correct, so a `Denied` in these proofs can only come from the property under test and never
/// from the rights gate — the wrong-end-of-the-pipe read this tree keeps finding.
fn map_cap(obj: u64) -> Cap {
    Cap::new(ObjKind::Memory, obj, Rights::MAP)
}

fn live_box(sb: &mut Sandboxer) -> SessionBox {
    sb.open_session(&os_rights(), &[Permission::Storage], cap_res())
}

fn confined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::sandboxed()), 1)
}

fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(&Admitted::from_grant(synthyrion_admit::fixture::first_party()), 1)
}

fn place_in(k: &mut Kernel, b: &SessionBox) -> u64 {
    let t = confined(k);
    assert!(k.place(t, &b.placement().expect("live box")), "the box is live, so placement succeeds");
    t
}

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [virt, len, 0, 0] })
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::Unmap, cap: map_cap(id), args: [virt, 0, 0, 0] })
}

const PAGE: u64 = 4096;

// ══ THE RECLAIM HALF ══════════════════════════════════════════════════════════════════════════════

/// **F-1 — `Unmap` RETURNS THE FRAME, AND THE SAME PHYSICAL FRAME COMES BACK.**
///
/// The sharpest single statement of item 2, and deliberately not phrased as "the count went down".
/// A count that drops proves only that some number changed; it is satisfied by an implementation that
/// decrements a counter and reclaims nothing. **Identity is the assertion**: map, record the physical
/// address, unmap, map again at a *different* virtual address, and require the same physical frame.
///
/// The second map uses a different virtual address on purpose. Re-mapping the same virtual address
/// could return the same physical frame for the wrong reason — a page table that never really tore the
/// entry down would translate it identically — so the reuse has to be observed through a fresh PTE.
#[test]
fn f_1_unmap_returns_the_frame_and_the_same_physical_frame_is_reissued() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);

    let baseline = k.frames_in_use();
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    let first = k.translate(t, 0x4000).0.expect("mapped").0;
    assert_eq!(k.frames_in_use(), baseline + 1 + REC, "exactly one frame was taken (and the tree's one record frame), of {}", k.frames_total());

    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(
        k.frames_in_use(),
        baseline + REC, // the data frame came back; the tree keeps its record frame until it is disposed
        "AND EXACTLY ONE CAME BACK — the arena is where it started, out of {}",
        k.frames_total()
    );

    assert_eq!(map(&mut k, t, 0x9000, PAGE), SysResult::Ok(0x9000), "a DIFFERENT virtual address");
    let second = k.translate(t, 0x9000).0.expect("mapped").0;
    assert_eq!(
        first, second,
        "THE SAME PHYSICAL FRAME CAME BACK — this is reuse, not merely a counter that moved"
    );
}

/// **F-2 — `dispose` RETURNS EVERY FRAME OF THE COLLECTED TREE, AND THEY ARE REUSABLE.**
///
/// `Unmap` reclaims one page at a time through a path the caller drives. Disposal reclaims a whole
/// tree at once through a path nobody drives page-by-page, so it is a separate mechanism and gets a
/// separate proof: the frames come out of the page tables themselves rather than out of any list.
///
/// Multi-page, because a single page cannot distinguish "walked the tree and freed everything" from
/// "freed the first leaf it found". The count is asserted as an exact before/after pair.
#[test]
fn f_2_dispose_returns_every_frame_of_the_tree_and_they_are_reusable() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let t = place_in(&mut k, &b);

    let baseline = k.frames_in_use();
    // Three separate mappings, deliberately spread far enough apart to sit under different PD entries,
    // so the teardown has to walk the tree rather than sweep one leaf table.
    assert_eq!(map(&mut k, t, 0x4000, PAGE * 2), SysResult::Ok(0x4000));
    assert_eq!(map(&mut k, t, 0x40_0000, PAGE), SysResult::Ok(0x40_0000));
    assert_eq!(map(&mut k, t, 0x4000_0000, PAGE), SysResult::Ok(0x4000_0000));
    // F28d unit A: the second and third mapping each build more tables in the window: a PT at 0x40_0000, then a PD and a PT at 0x4000_0000: three more table pairs (MEASURED: 30 in use, baseline 10)
    const MORE_TABLES: usize = 2 * 3;
    assert_eq!(k.frames_in_use(), baseline + 4 + REC + MORE_TABLES, "four pages, four frames (and the tree's window frames), of {}", k.frames_total());

    let held: Vec<u64> = [0x4000, 0x5000, 0x40_0000, 0x4000_0000]
        .iter()
        .map(|&v| k.translate(t, v).0.expect("mapped").0)
        .collect();

    // IDENTITY, not counts, with no reliance on allocation order: the free pool is SNAPSHOT before and right after the disposal, so the set of frames the disposal returned is NAMED; then again after the new box
    // exists, so the set of frames the new box took is NAMED, and the two sets are compared as sets.
    let free_before: std::collections::BTreeSet<u64> = k.free_frame_set().into_iter().collect();
    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")), "the tree is collected");
    assert_eq!(
        k.frames_in_use(),
        baseline,
        "AND ALL FOUR FRAMES CAME BACK — not one, not three, of {}",
        k.frames_total()
    );
    let free_after: std::collections::BTreeSet<u64> = k.free_frame_set().into_iter().collect();
    let freed: std::collections::BTreeSet<u64> = free_after.difference(&free_before).copied().collect();
    assert!(held.iter().all(|h| freed.contains(h)), "THE DEAD BOX'S FOUR DATA FRAMES ARE ALL IN THE FREED SET (the frames the disposal returned): {held:x?} of {freed:x?}");
    assert_eq!(freed.len(), REC + MORE_TABLES + 4, "the disposal returned the four data frames and every window frame of the tree: {} frames", freed.len());

    // Reusable, not merely counted: a new box's tree and mappings must draw from exactly those frames. The new tree takes its own frames first (root, tables, sidecars, spare), then the data frames: TEN pages make
    // tree (REC) + data (10) = the whole freed set, so nothing fresh may be drawn.
    let b2 = live_box(&mut sb);
    let t2 = place_in(&mut k, &b2);
    assert_eq!(map(&mut k, t2, 0x1000, PAGE * 10), SysResult::Ok(0x1000));
    let data_new: std::collections::BTreeSet<u64> = (0..10).map(|i| k.translate(t2, 0x1000 + i * PAGE).0.expect("mapped").0).collect();
    assert_eq!(data_new.len(), 10, "ten distinct frames");
    let free_now: std::collections::BTreeSet<u64> = k.free_frame_set().into_iter().collect();
    let taken: std::collections::BTreeSet<u64> = free_after.difference(&free_now).copied().collect();
    assert!(taken.is_subset(&freed), "EVERY frame the new box took (tree and data) is one the dead box returned: nothing fresh was drawn; fresh: {:x?}", taken.difference(&freed).collect::<Vec<_>>());
    assert_eq!(taken, freed, "and every returned frame was taken again (the counts are equal and the sets are equal)");
    assert!(data_new.is_subset(&taken), "the new box's data frames are among them");
    let tree_new: std::collections::BTreeSet<u64> = taken.difference(&data_new).copied().collect();
    assert_eq!(tree_new.len(), REC, "the new tree's own frames (root, tables, sidecars, spare) are the rest of the freed set");
    // the dead box's four data frames are each REISSUED, named by the role they now have: a data frame of the new box, or a frame of its tree
    let (as_data, as_tree): (Vec<u64>, Vec<u64>) = held.iter().copied().partition(|h| data_new.contains(h));
    assert!(as_tree.iter().all(|h| tree_new.contains(h)), "every dead data frame that is not a data frame of the new box is a frame of its tree");
    assert_eq!(as_data.len() + as_tree.len(), 4, "all four dead data frames are reissued ({} as data frames of the new box {as_data:x?}, {} as frames of its tree {as_tree:x?})", as_data.len(), as_tree.len());
}

/// **F-3 — DISJOINTNESS SURVIVES REUSE: two LIVE boxes never share a physical frame.**
///
/// The property the old bump allocator got for free and this change has to re-earn. `X-C` was true
/// because frames were never reissued at all; now they are, so "box A cannot reach box B's memory" as a
/// statement about *physical* pages depends on the allocator's bitmap invariant instead — `alloc`
/// returns only frames whose bit is clear.
///
/// Closed enumeration: **3 boxes x 4 pages = 12 frames**, and all 12 must be distinct. Asserted from
/// the VALUES (sort, dedup, length) rather than by trusting the fixture to have produced distinct
/// boxes, because the fixture cannot produce colliding roots and so cannot be the thing under test.
#[test]
fn f_3_two_live_boxes_never_share_a_physical_frame_even_with_reuse() {
    const BOXES: usize = 3;
    const PAGES: u64 = 4;
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let mut frames = Vec::new();
    for _ in 0..BOXES {
        let b = live_box(&mut sb);
        let t = place_in(&mut k, &b);
        assert_eq!(map(&mut k, t, 0x4000, PAGE * PAGES), SysResult::Ok(0x4000));
        for i in 0..PAGES {
            frames.push(k.translate(t, 0x4000 + i * PAGE).0.expect("mapped").0);
        }
    }

    assert_eq!(frames.len(), BOXES * PAGES as usize, "12 frames observed — the disclosed denominator");
    let mut sorted = frames.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(
        sorted.len(),
        BOXES * PAGES as usize,
        "ALL 12 ARE DISTINCT — no live box shares a physical frame with another, out of {} arena frames",
        k.frames_total()
    );
}

// ══ THE SURVIVOR HALF — what a too-aggressive "free" would break ═══════════════════════════════════

/// **F-4 — A LIVE BOX'S FRAMES ARE UNTOUCHED BY ANOTHER BOX'S DISPOSAL.**
///
/// **The survivor half, and the reason this suite is trustworthy.** Every assertion in `F-1`/`F-2` is
/// satisfied by a `dispose` that returned the *entire* arena to the free pool: the count would drop, and
/// a reallocation would hand back a frame that had been in use. Only asking about a box that was NOT
/// disposed distinguishes the two.
///
/// The live box's pages must still resolve to **the same physical addresses** afterwards — identity
/// again, not merely "still mapped". A frame silently returned to the pool while a PTE still points at
/// it is the worst outcome available here: the mapping keeps working right up until something else is
/// handed the same frame.
#[test]
fn f_4_a_live_boxs_frames_survive_another_boxs_disposal() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let survivor = live_box(&mut sb);
    let ts = place_in(&mut k, &survivor);
    assert_eq!(map(&mut k, ts, 0x4000, PAGE * 3), SysResult::Ok(0x4000));
    let before: Vec<u64> =
        (0..3).map(|i| k.translate(ts, 0x4000 + i * PAGE).0.expect("mapped").0).collect();

    let mut doomed = live_box(&mut sb);
    let td = place_in(&mut k, &doomed);
    assert_eq!(map(&mut k, td, 0x4000, PAGE * 2), SysResult::Ok(0x4000));
    assert_ne!(
        survivor.aspace_root(),
        doomed.aspace_root(),
        "the two boxes really are two boxes — asserted from the values, not assumed of the fixture"
    );

    let in_use = k.frames_in_use();
    assert!(sb.close(&mut doomed));
    assert!(k.dispose(&doomed.disposal().expect("scrubbed")));
    assert_eq!(
        k.frames_in_use(),
        in_use - 2 - REC, // the doomed tree's record frame goes with it
        "EXACTLY the dead box's two frames came back — not three, and not the whole arena, of {}",
        k.frames_total()
    );

    let after: Vec<u64> =
        (0..3).map(|i| k.translate(ts, 0x4000 + i * PAGE).0.expect("still mapped").0).collect();
    assert_eq!(
        before, after,
        "AND THE LIVE BOX'S THREE FRAMES ARE THE SAME PHYSICAL ADDRESSES — nothing else moved"
    );
}

/// **F-5 — A LIVE BOX'S FRAMES CANNOT BE HANDED TO ANYONE ELSE AFTER A DISPOSAL.**
///
/// `F-4` proves the survivor's PTEs still resolve. That is necessary and not sufficient: a `dispose`
/// that wrongly returned the survivor's frames to the free pool would leave those PTEs resolving
/// exactly as before — the page table is not consulted by the allocator — right up until a later
/// allocation handed the same frame to a different box. `F-4` would stay green through that.
///
/// So this drains a slice of the arena *after* the disposal and requires that not one of the frames
/// issued is one the survivor holds. That is the assertion the aliasing bug has to fail.
#[test]
fn f_5_a_survivors_frames_are_never_reissued_to_another_box() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let survivor = live_box(&mut sb);
    let ts = place_in(&mut k, &survivor);
    assert_eq!(map(&mut k, ts, 0x4000, PAGE * 3), SysResult::Ok(0x4000));
    let held: Vec<u64> =
        (0..3).map(|i| k.translate(ts, 0x4000 + i * PAGE).0.expect("mapped").0).collect();

    let mut doomed = live_box(&mut sb);
    let td = place_in(&mut k, &doomed);
    assert_eq!(map(&mut k, td, 0x4000, PAGE * 2), SysResult::Ok(0x4000));
    assert!(sb.close(&mut doomed));
    assert!(k.dispose(&doomed.disposal().expect("scrubbed")));

    // Draw 16 frames into a fresh box and check none of them is one the survivor still holds.
    const DRAW: u64 = 16;
    let b3 = live_box(&mut sb);
    let t3 = place_in(&mut k, &b3);
    assert_eq!(map(&mut k, t3, 0x10_0000, PAGE * DRAW), SysResult::Ok(0x10_0000));
    for i in 0..DRAW {
        let f = k.translate(t3, 0x10_0000 + i * PAGE).0.expect("mapped").0;
        assert!(
            !held.contains(&f),
            "frame {:#x} was issued to a third box while the SURVIVOR still maps it — a disposal that \
             over-collected would alias here, and F-4's translate check would not have noticed",
            f
        );
    }
    // And the survivor is still intact after all that drawing.
    let after: Vec<u64> =
        (0..3).map(|i| k.translate(ts, 0x4000 + i * PAGE).0.expect("still mapped").0).collect();
    assert_eq!(held, after, "the survivor's frames are unchanged after 16 further allocations");
}

// ══ THE EDGES THE FIXTURE COULD NOT PRODUCE ═══════════════════════════════════════════════════════

/// **F-6 — AN EXHAUSTED ARENA REFUSES, AND LEAVES NOTHING HALF-INSTALLED.**
///
/// The gap the fixture audit named first: `alloc_frame` can now return `None`, and the bump source it
/// replaced could not fail at all, so this path has never been exercised by anything.
///
/// Two assertions, and the second is the one that matters. Refusing an oversized map is easy; refusing
/// it **without leaking the frames already taken** is what the two-phase reserve exists for. A naive
/// loop that allocated and mapped page-by-page would return `Invalid` here and keep every frame it had
/// taken before hitting the wall — the arena would shrink on a call that reported failure, and
/// `frames_in_use` alone would still look plausible.
#[test]
fn f_6_an_oversized_map_is_refused_and_reclaims_every_frame_it_reserved() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);

    let total = k.frames_total() as u64;
    let before = k.frames_in_use();
    assert_eq!(before, TABLE, "a fresh kernel has handed out nothing, of {}", total);

    // One page more than the whole arena: unsatisfiable by construction, and the request is large
    // enough that a page-by-page implementation would have taken every frame before failing.
    let r = map(&mut k, t, 0x10_0000, PAGE * (total + 1));
    assert_eq!(r, SysResult::Invalid, "an unsatisfiable map is REFUSED, not reported Ok");
    assert_eq!(
        k.frames_in_use(),
        before,
        "AND EVERY RESERVED FRAME WENT BACK — the arena is untouched at 0 of {}, which a page-by-page \
         allocator would have failed",
        total
    );
    assert_eq!(k.translate(t, 0x10_0000).0, None, "and not one PTE was installed");

    // The arena still works afterwards: the refusal did not corrupt the allocator.
    assert_eq!(map(&mut k, t, 0x10_0000, PAGE), SysResult::Ok(0x10_0000));
    assert_eq!(k.frames_in_use(), TABLE + 1 + REC, "a normal map still succeeds after the refusal, of {}", total);
}

/// **F-7 — CLOSED ENUMERATION: N BOXES DISPOSED ONE AT A TIME RETURN EXACTLY THEIR OWN FRAMES.**
///
/// The reclaim stated over a closed set rather than sampled once. **4 boxes x 3 pages = 12 frames**,
/// disposed one at a time, each disposal required to drop the in-use count by exactly 3 and to leave
/// every remaining box's frames at their original physical addresses.
///
/// The tuple count is disclosed in the assertions rather than left implicit. A "step by one" property
/// checked only at the ends would be satisfied by a teardown that returned everything on the final
/// disposal, which is the too-aggressive shape this suite is built to catch.
#[test]
fn f_7_closed_enumeration_each_disposal_returns_exactly_its_own_frames() {
    const BOXES: usize = 4;
    const PAGES: u64 = 3;
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let mut boxes = Vec::new();
    let mut tasks = Vec::new();
    let mut frames: Vec<Vec<u64>> = Vec::new();
    for _ in 0..BOXES {
        let b = live_box(&mut sb);
        let t = place_in(&mut k, &b);
        assert_eq!(map(&mut k, t, 0x4000, PAGE * PAGES), SysResult::Ok(0x4000));
        frames.push((0..PAGES).map(|i| k.translate(t, 0x4000 + i * PAGE).0.expect("mapped").0).collect());
        boxes.push(b);
        tasks.push(t);
    }
    assert_eq!(
        k.frames_in_use(),
        TABLE + BOXES * PAGES as usize + BOXES * REC,
        "12 frames in use across 4 boxes — the disclosed denominator, of {}",
        k.frames_total()
    );

    for (i, bx) in boxes.iter_mut().enumerate() {
        let expected = k.frames_in_use() - PAGES as usize - REC;
        assert!(sb.close(bx));
        assert!(k.dispose(&bx.disposal().expect("scrubbed")));
        assert_eq!(
            k.frames_in_use(),
            expected,
            "disposal {} of {} returned EXACTLY its own {} frames",
            i + 1,
            BOXES,
            PAGES
        );
        // THE SURVIVOR HALF, INSIDE THE ENUMERATION: every box not yet disposed still resolves its
        // pages to the same physical frames. This is what a `clear()`-style teardown fails on.
        for (j, want) in frames.iter().enumerate().skip(i + 1) {
            let got: Vec<u64> =
                (0..PAGES).map(|p| k.translate(tasks[j], 0x4000 + p * PAGE).0.expect("alive").0).collect();
            assert_eq!(&got, want, "box {} was not yet disposed and its frames are unchanged", j);
        }
    }
    assert_eq!(k.frames_in_use(), TABLE, "after all 4 disposals the arena is whole again, of {}", k.frames_total());
}

/// **F-8 — TWO TASKS IN ONE BOX SHARE A TREE, AND ITS FRAMES ARE ACCOUNTED ONCE.**
///
/// The second gap the fixture audit named: `confined()` plus one `live_box()` gives one task per box,
/// so the fixture cannot express task A releasing a page task B still holds. A second `Placement` is
/// minted from the same box here on purpose — legal, because `placement()` takes `&self`.
///
/// Two things are proven that a per-task accounting would get wrong. Task B's `Unmap` returns the frame
/// once and not twice (a double free would corrupt the bitmap and later alias). And disposing the box
/// returns the frames of **both** tasks' mappings, because the tree is per-root: a teardown that walked
/// one task's map list would leave the other's frames leaked.
#[test]
fn f_8_two_tasks_in_one_box_share_a_tree_and_its_frames_are_accounted_once() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let ta = place_in(&mut k, &b);
    let tb = place_in(&mut k, &b);
    assert_eq!(
        k.aspace_root(ta),
        k.aspace_root(tb),
        "both tasks are in ONE box, so they share ONE address-space root"
    );

    assert_eq!(map(&mut k, ta, 0x4000, PAGE), SysResult::Ok(0x4000), "task A maps a page");
    assert_eq!(map(&mut k, tb, 0x8000, PAGE * 2), SysResult::Ok(0x8000), "task B maps two");
    assert_eq!(k.frames_in_use(), TABLE + 3 + REC, "three frames in the shared tree (and its record frame), of {}", k.frames_total());

    // B releases one page. Exactly one frame comes back — not two, and not zero.
    assert_eq!(unmap(&mut k, tb, 0x8000), SysResult::Ok(PAGE * 2));
    assert_eq!(k.frames_in_use(), TABLE + 1 + REC, "B's two frames returned, A's one remains, of {}", k.frames_total());
    assert!(k.translate(ta, 0x4000).0.is_some(), "AND TASK A'S PAGE IS UNDISTURBED by B's unmap");

    // Disposal collects what is left of the shared tree — A's frame, which no list of B's would name.
    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")));
    assert_eq!(
        k.frames_in_use(),
        TABLE,
        "the shared tree's remaining frame came back too — a per-task teardown would have leaked it"
    );
}

/// **F-9 — THE KERNEL'S OWN FRAMES ARE NEVER COLLECTED BY A BOX DISPOSAL.**
///
/// The survivor half aimed at the one space no box owns. An unconfined task maps into
/// `KERNEL_ASPACE_ROOT`, a different tree from any box's, and a `dispose` that over-collected would take
/// the kernel's frames along with the box's — the most damaging version of the too-aggressive neuter,
/// because the kernel's own mappings have no owner to notice.
#[test]
fn f_9_a_box_disposal_never_reclaims_the_kernels_own_frames() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let sys = unconfined(&mut k);
    assert_eq!(map(&mut k, sys, 0x8000, PAGE * 2), SysResult::Ok(0x8000));
    let kernel_frames: Vec<u64> =
        (0..2).map(|i| k.translate(sys, 0x8000 + i * PAGE).0.expect("mapped").0).collect();

    let mut b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(k.address_space_count(), 2, "the kernel's tree and the box's tree are DIFFERENT trees");
    assert_eq!(k.frames_in_use(), TABLE + 3 + 2 * REC, "two kernel frames, one box frame (and a record frame in each tree), of {}", k.frames_total());

    assert!(sb.close(&mut b));
    let d = b.disposal().expect("scrubbed");
    assert_ne!(d.aspace_root(), microkernel::KERNEL_ASPACE_ROOT, "no disposal names the kernel's root");
    assert!(k.dispose(&d));

    assert_eq!(k.frames_in_use(), TABLE + 2 + REC, "ONLY the box's one frame (and its record frame) came back, of {}", k.frames_total());
    let after: Vec<u64> =
        (0..2).map(|i| k.translate(sys, 0x8000 + i * PAGE).0.expect("still mapped").0).collect();
    assert_eq!(kernel_frames, after, "AND THE KERNEL'S OWN FRAMES ARE THE SAME PHYSICAL ADDRESSES");
}

/// **F-10 — A RECLAIMED FRAME IS SCRUBBED AT TEARDOWN, NOT LAZILY AT REUSE.**
///
/// The third gap the fixture audit named, and the one this change *created*: before frames were
/// reusable, "no data crosses a teardown" was true because the frame was never handed out again. That
/// reason is now gone, so the property needs a measurement of its own — and `translate` cannot provide
/// one, because it reports whether a mapping exists and never what the frame holds.
///
/// `physical_frame_word` bypasses every page table, so the reclaimed frame is read **while it is sitting
/// in the free pool and belongs to nobody**. That distinguishes the two implementations a mapped read
/// could not: scrub-at-free destroys the bytes at the moment of teardown, while scrub-at-alloc leaves
/// them resident in reclaimed memory indefinitely — for the whole boot, if nothing happens to want that
/// frame. R-3 says the sandbox is disposable, and the second is not that.
///
/// Enumerated over **both release paths**, because they are different code: `Unmap` frees a frame it
/// read out of one PTE, `dispose` frees every leaf of a whole tree.
#[test]
fn f_10_a_reclaimed_frame_is_scrubbed_at_teardown_on_both_release_paths() {
    const SECRET_A: u64 = 0xA11C_E5EC_2E75_0001;
    const SECRET_B: u64 = 0xB0B5_5EC2_E750_0002;

    // ── path 1: Unmap ──
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    let f1 = k.translate(t, 0x4000).0.expect("mapped").0;
    assert!(k.write_frame_word(t, 0x4000, SECRET_A));
    assert_eq!(k.physical_frame_word(f1), SECRET_A, "the secret is really in the frame");

    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(
        k.physical_frame_word(f1),
        0,
        "SCRUBBED BY UNMAP — read straight from physical memory while the frame belongs to nobody, so \
         a scrub deferred until the next allocation would show SECRET_A here"
    );

    // ── path 2: dispose ──
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE * 2), SysResult::Ok(0x4000));
    let f2 = k.translate(t, 0x4000).0.expect("mapped").0;
    let f3 = k.translate(t, 0x5000).0.expect("mapped").0;
    assert!(k.write_frame_word(t, 0x4000, SECRET_A));
    assert!(k.write_frame_word(t, 0x5000, SECRET_B));

    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")));
    assert_eq!(k.physical_frame_word(f2), 0, "SCRUBBED BY DISPOSE — first frame of the collected tree");
    assert_eq!(k.physical_frame_word(f3), 0, "and the second: every leaf, not just the one found first");

    // And the reissued frame reads as zero through a real mapping too — the same fact from the other
    // side, which is what a task would actually observe.
    let b2 = live_box(&mut sb);
    let t2 = place_in(&mut k, &b2);
    assert_eq!(map(&mut k, t2, 0x20_0000, PAGE * 2), SysResult::Ok(0x20_0000));
    for i in 0..2 {
        assert_eq!(
            k.frame_word(t2, 0x20_0000 + i * PAGE).0,
            Some(0),
            "the new box reads ZERO out of a frame the dead box wrote a secret into"
        );
    }
}

// ══ THE TASK REAP (the second open item, closed here) ══════════════════════════════════════════════

/// **F-11 — DISPOSAL REAPS EVERY TASK OF THE DEAD BOX, AND ONLY THOSE.**
///
/// The item `D-8` surfaced and the previous pass logged rather than did, on the stated grounds that
/// task lifecycle "belongs to `synthyrion_proc`/`synthyrion_task`". Re-read before acting on that note: the rows
/// left behind are in **`Kernel::tasks`**, this kernel's own table — `synthyrion_task::TaskTable` and
/// `synthyrion_proc::ProcTable` are different tables with their own lifecycles, untouched here. There is
/// exactly one owner of the rows in question, so the concern that deferred the work did not apply.
///
/// **Both halves.** Two tasks in the doomed box and two in a survivor: the disposal must remove exactly
/// the two, and the survivor's two must still be schedulable and still translate their pages. A reap
/// that swept the whole table would satisfy every "the dead task is gone" assertion.
#[test]
fn f_11_disposal_reaps_the_dead_boxs_tasks_and_leaves_every_other_task_alone() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let survivor = live_box(&mut sb);
    let s1 = place_in(&mut k, &survivor);
    let s2 = place_in(&mut k, &survivor);
    assert_eq!(map(&mut k, s1, 0x4000, PAGE), SysResult::Ok(0x4000));

    let mut doomed = live_box(&mut sb);
    let d1 = place_in(&mut k, &doomed);
    let d2 = place_in(&mut k, &doomed);
    assert_eq!(map(&mut k, d1, 0x4000, PAGE), SysResult::Ok(0x4000));

    for id in [s1, s2, d1, d2] {
        assert!(k.aspace_root(id).is_some(), "all four tasks exist before the disposal");
    }

    assert!(sb.close(&mut doomed));
    assert!(k.dispose(&doomed.disposal().expect("scrubbed")));

    assert_eq!(k.aspace_root(d1), None, "the dead box's first task is REAPED");
    assert_eq!(k.aspace_root(d2), None, "AND its second — a reap that stopped at one would leak it");
    // THE SURVIVOR HALF: a reap that cleared the table would pass every assertion above.
    assert_eq!(k.aspace_root(s1), Some(survivor.aspace_root()), "the LIVE box's first task stands");
    assert_eq!(k.aspace_root(s2), Some(survivor.aspace_root()), "and its second");
    assert!(k.translate(s1, 0x4000).0.is_some(), "and the live box's mapping still resolves");
}

/// **F-12 — A BOX THAT NEVER MAPPED ANYTHING STILL HAS ITS TASKS REAPED.**
///
/// The quiet case. `dispose` returns `false` for a box that materialised no tree (`D-3` pins that, and
/// it is deliberately unchanged), so tying the reap to a successful tree collection would leave exactly
/// the tasks with no mapping behind — the ones with nothing to make them visible. The reap therefore
/// runs before the tree lookup and unconditionally, and this proof is why.
#[test]
fn f_12_a_box_that_mapped_nothing_still_has_its_tasks_reaped() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert!(k.aspace_root(t).is_some(), "the task is placed");
    assert_eq!(k.address_space_count(), 0, "but nothing was mapped, so no tree exists");

    assert!(sb.close(&mut b));
    assert!(
        !k.dispose(&b.disposal().expect("scrubbed")),
        "dispose still reports FALSE — no tree was collected, and D-3's distinction is preserved. \
         NOTE the shape: this asserts the RETURN VALUE only. That `false` is not evidence the reap \
         happened, and the reap is asserted separately below — 'it reported false' and 'it did the \
         work' are two claims, and this tree has already shipped a `!move_into(..)` that was satisfied \
         by a function returning false AFTER deleting the whole tree."
    );
    assert_eq!(k.aspace_root(t), None, "AND THE TASK WAS REAPED ANYWAY — the return value is about the \
         tree, not about whether anything happened");
}

/// **F-13 — A PARKED TASK IS NEVER REAPED BY ANY DISPOSAL.**
///
/// A task awaiting placement carries `aspace_root == 0`, and so does an unconfined task that was never
/// given a space. A reap keyed on the root must exclude `0`, or a single disposal would sweep away
/// every parked subject in the system — subjects that were never in that box, or in any box.
///
/// `Disposal` can never carry root `0` today (it comes from a real box, whose root is `>= 0x1_0000`),
/// so the guard is currently unreachable from outside. It is proven anyway: a guard that depends on a
/// value being unreachable stops working the moment the value becomes reachable, and this is the exact
/// shape of "a check that cannot fail" the tree keeps finding.
#[test]
fn f_13_a_parked_or_unconfined_task_survives_every_disposal() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let parked = confined(&mut k); // spawned confined, never placed
    assert_eq!(k.aspace_root(parked), Some(0), "a parked task carries root 0");
    assert!(k.awaiting_placement(parked), "and is awaiting placement");

    let sys = unconfined(&mut k);
    assert_eq!(k.aspace_root(sys), Some(0), "an unconfined task also carries root 0");
    assert_eq!(map(&mut k, sys, 0x8000, PAGE), SysResult::Ok(0x8000), "and maps into the kernel space");

    let mut b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")));

    assert_eq!(k.aspace_root(t), None, "the box's own task is reaped");
    assert_eq!(k.aspace_root(parked), Some(0), "THE PARKED TASK SURVIVES — root 0 is not a box root");
    assert_eq!(k.aspace_root(sys), Some(0), "AND SO DOES THE UNCONFINED ONE");
    assert!(k.translate(sys, 0x8000).0.is_some(), "whose kernel-space mapping is undisturbed");
}

// ══ THE REACH TRIAGE ══════════════════════════════════════════════════════════════════════════════

/// **F-14 — `physical_frame_word` IS TOTAL OVER `u64` AND LEAKS NOTHING** — the `synthyrion_reach` prime
/// candidate at `microkernel/src/lib.rs`, discharged rather than argued away.
///
/// The sweep flags it as a public fn indexing a map under a key derived from caller input (the Defect-4
/// shape). The triage in its doc comment claims three things; a claim in a comment is not a proof, so
/// each is enumerated here.
///
/// **Closed enumeration, disclosed tuple count: 12 boundary values** — `0`, the arena base and its
/// neighbours, `u64::MAX` and the last frame boundary, plus in-arena addresses. These are the values
/// where `phys - (phys % FRAME_SIZE)` could underflow or wrap if it were written differently, not a
/// random sample: the interior of the range is covered by `F-10`, which reads real reclaimed frames.
#[test]
fn f_14_physical_frame_word_is_total_and_reveals_nothing_it_should_not() {
    const PROBES: [u64; 12] = [
        0,
        1,
        PAGE - 1,
        PAGE,
        0x0FFF_FFFF,     // one below the arena base
        0x1000_0000,     // the arena base itself
        0x1000_0FFF,     // last byte of frame 0
        0x1000_1000,     // frame 1
        0x2000_0000,     // above the arena's 256 MiB
        u64::MAX - 1,
        u64::MAX - (u64::MAX % PAGE),
        u64::MAX,
    ];

    // A kernel that has never mapped anything: EVERY probe reads zero, and none of them panics.
    let k = kernel();
    let mut zeros = 0usize;
    for p in PROBES {
        assert_eq!(k.physical_frame_word(p), 0, "an empty kernel reveals nothing at {p:#x}");
        zeros += 1;
    }
    assert_eq!(zeros, PROBES.len(), "all {} probes evaluated — the disclosed denominator", PROBES.len());

    // Now with a live secret in a real frame. Every probe EXCEPT the one naming that frame still reads
    // zero — so the function cannot be swept to discover what other frames hold.
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let b = live_box(&mut sb);
    let t = place_in(&mut k, &b);
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    let held = k.translate(t, 0x4000).0.expect("mapped").0;
    const SECRET: u64 = 0x5EC7_0000_0000_5EC7;
    // F28d unit A: the task's first data frame is no longer arena frame 0 (the tree's own table-window frames come first), so the fixed probes can no longer name it; the holding frame's first and last byte and its
    // two neighbours are ADDED to the probe set (derived from where the frame really is), and every other probe is unchanged.
    let hf = held - (held % PAGE);
    let mut probes: Vec<u64> = PROBES.to_vec();
    probes.extend([hf, hf + PAGE - 1, hf.saturating_sub(PAGE), hf + PAGE]);
    assert!(k.write_frame_word(t, 0x4000, SECRET), "the live task writes into its own frame");

    let mut nonzero = 0usize;
    for p in probes.iter().copied() {
        let got = k.physical_frame_word(p);
        if p - (p % PAGE) == held - (held % PAGE) {
            assert_eq!(got, SECRET, "the frame that really holds it reads it back at {p:#x}");
            nonzero += 1;
        } else {
            assert_eq!(got, 0, "and NO other address reveals it — {p:#x} reads zero");
        }
    }
    // **THE FIRST FORM OF THIS ASSERTION WAS WRONG AND IS RECORDED RATHER THAN EDITED AWAY.** It read
    // `assert_eq!(nonzero, 1, ...)` and failed with `left: 2` — because `0x1000_0000` and `0x1000_0FFF`
    // are two probes inside the SAME frame, and both legitimately reveal it. The property is per-FRAME,
    // not per-address, so the honest count is over distinct frames. Had the probe set happened to hold
    // only one address per frame, the wrong assertion would have passed and this file would contain a
    // test that agreed with itself for a reason that was not the property.
    let probe_frames_holding: usize = {
        let mut fr: Vec<u64> = probes.iter().map(|p| p - (p % PAGE)).collect();
        fr.sort_unstable();
        fr.dedup();
        fr.into_iter().filter(|f| *f == held - (held % PAGE)).count()
    };
    assert_eq!(probe_frames_holding, 1, "exactly ONE distinct frame among the probes holds the secret");
    // Derived, not hardcoded: how many PROBE ADDRESSES fall inside that one frame. Writing `2` here
    // would silently depend on the task having been handed frame 0, and would start lying the day the
    // allocator's first fit changed — the hardcoded-length silent dependency this tree has logged.
    let probe_addrs_in_that_frame =
        probes.iter().filter(|p| *p - (*p % PAGE) == held - (held % PAGE)).count();
    assert_eq!(
        nonzero, probe_addrs_in_that_frame,
        "every probe address inside the holding frame reveals it, and no other does — {nonzero} of {} \
         probes, which is why the count above is stated per-FRAME and not per-address",
        PROBES.len()
    );
    assert!(probe_addrs_in_that_frame >= 2, "and the probe set deliberately puts >1 address in a frame");

    // And it is `&self`: the map did not grow by being probed, so a hostile key cannot be used to
    // exhaust memory. Frames in use is the observable that would move if it had.
    assert_eq!(k.frames_in_use(), TABLE + 1 + REC, "one frame in use (and the tree's record frame), of {} — probing allocated nothing", k.frames_total());
}
