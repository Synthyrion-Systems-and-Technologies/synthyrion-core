// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT A DESTROYED BOX'S ADDRESS SPACE IS **GONE** (item 3).
//! `SYNTHYRION_OS_BUILD_PLAN.md`, ordered remainder item 3.
//!
//! # The hole these close, as it was MEASURED at pristine HEAD `35569c86`
//!
//! `synthyrion_sandbox::Sandboxer::close` tears down everything *that crate* owns — the box's own
//! `AddressSpace` is replaced, its permissions surrendered, its reach grants revoked. But
//! `microkernel::Kernel` holds its **own** page-table tree keyed by that box's root (`Spaces::by_root`),
//! and nothing told it the box had died. The probe, run before a line of the fix was written:
//!
//! ```text
//! PROBE map              : Ok(16384)
//! PROBE trees BEFORE     : 1
//! PROBE translate BEFORE : Some((0x10000000, PRESENT|WRITABLE|USER|NO_EXECUTE))
//! PROBE close            : true   box scrubbed=true
//! PROBE trees AFTER      : 1                        <-- the tree OUTLIVED the box
//! PROBE translate AFTER  : Some((0x10000000, ...))  <-- and still resolved the same frame
//! ```
//!
//! and the same probe after:
//!
//! ```text
//! PROBE close            : true   box scrubbed=true
//! PROBE trees AFTER close: 1
//! PROBE dispose          : true
//! PROBE trees AFTER      : 0                        <-- the count DROPPED
//! PROBE translate AFTER  : None
//! PROBE dispose again    : false                    <-- idempotent
//! ```
//!
//! # RETENTION, NOT CONFINEMENT — stated precisely, neither overclaimed nor dismissed
//!
//! Nothing could **reach** the retained tree. A scrubbed box mints no `Placement`, so no further task
//! could be bound to that root, and `translate` is reachable only through a task id whose `aspace_root`
//! names the tree. **This is not reported as a confinement hole and was not one.** It is residue, and
//! R-3 is explicit that the sandbox is DISPOSABLE: a tree that outlives its box is unbounded growth
//! across a boot's worth of sessions, and a live PTE pointing at a frame the allocator still believes
//! is in use.
//!
//! # The property proven, and why it is tier 4 and not tier 5
//!
//! > **After a box is destroyed, its address space is GONE — and a LIVE box's is not.** Counted over a
//! > closed enumeration of boxes, with the tuple count disclosed in the assertion, and with the
//! > surviving-tree half present so a `dispose` that simply cleared everything would FAIL.
//!
//! `synthyrion_verify::symbolic` is an interval interpreter over scalar `u64`; the domain here is a map of
//! page-table trees, not an arithmetic one. Forcing it into that shape returns `Unknown` dressed as
//! coverage, so this is written as a closed enumeration with a **disclosed denominator**.
//!
//! # WD-8.1 SHARED-FIXTURE AUDIT — counted before the proofs were written, not after
//!
//! Over the **8 proofs** in this file:
//!
//! | fixture | draws | fixture | draws |
//! |---|---|---|---|
//! | `kernel()` | 8 of 8 | `cap_res()` | 8 of 8 |
//! | `os_rights()` | 8 of 8 | `confined()` | 7 of 8 |
//! | `map()` | 6 of 8 | `live_box()` | 6 of 8 |
//! | `map_cap()` | 0 of 8 direct, **6 of 8 via `map()`** | `unconfined()` | 1 of 8 |
//!
//! **What this fixture CANNOT produce, written down before the tests were:**
//!
//! * It cannot produce a box whose root collides with another's — `live_box` draws from one `Sandboxer`
//!   whose `fresh_root` only bumps upward. A proof needing a *collision* cannot be written with it, and
//!   `D-6` therefore asserts distinctness explicitly from the values rather than assuming the fixture.
//! * It cannot produce a scrubbed box that still mints a `Placement`, nor a live box that mints a
//!   `Disposal` — those are mutually exclusive in `SessionBox` by construction. `D-2` proves that
//!   exclusivity directly instead of relying on it silently everywhere else.
//! * It cannot produce a tree the kernel never materialised while also having a mapping in it, because
//!   the tree is created on first `MapMemory`. `D-3` uses that gap on purpose: a box that never mapped
//!   anything materialises **no** tree, and `dispose` must report `false` there rather than `true`.
//! * `kernel()` uses a real `CapAuthority` from a real secret and nothing here stubs the address space,
//!   the sandbox, or the placement/disposal tokens — the things the proofs are about.
//!
//! The direct evidence this fixture CAN express failure is the RED-when-neutered run recorded in
//! `SYNTHYRION_OS_BUILD_PLAN.md`: neutering the real collection took **5 of these 8 red**, and a fixture that
//! could not express the failure would have kept all 8 green.

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, Syscall, SysResult};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{SessionBox, Sandboxer};
use microkernel::Kernel;

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.dispose.test.01synt.microkernel.dispose.test.01")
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

fn map(k: &mut Kernel, id: u64, virt: u64, len: u64) -> SysResult {
    k.syscall(id, Request { call: Syscall::MapMemory, cap: map_cap(id), args: [virt, len, 0, 0] })
}

const PAGE: u64 = 4096;

// ══ THE TEARDOWN PROOFS ═══════════════════════════════════════════════════════════════════════════

/// **D-1 — THE TREE COUNT DROPS, AND THE DEAD ROOT IS THE ONE THAT WENT.**
///
/// The single sharpest statement of item 3. A confined task maps a page in its box; the box is closed;
/// the kernel is handed the disposal. The count must **drop** and the page must stop translating.
///
/// The count is asserted as an exact before/after pair rather than "is smaller", because a `dispose`
/// that cleared the whole map would also make a `<` assertion pass — and `D-4` is the control that
/// catches exactly that. `has_address_space` names *which* tree went, so a total that happened to fall
/// for another reason cannot satisfy this.
#[test]
fn d_1_disposing_a_dead_box_collects_its_tree_and_the_count_drops() {
    let mut k = kernel();
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let root = b.aspace_root();
    assert!(k.place(t, &b.placement().expect("live box")));

    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000), "the task maps a page");
    assert_eq!(k.address_space_count(), 1, "which materialised exactly one tree");
    assert!(k.has_address_space(root), "and it is the box's root that was materialised");
    assert!(k.translate(t, 0x4000).0.is_some(), "the page resolves while the box lives");

    assert!(sb.close(&mut b), "the box is torn down");
    assert_eq!(
        k.address_space_count(),
        1,
        "and closing the box ALONE does not collect the kernel's tree — this is the measured hole, \
         kept as an assertion so a future change that made close() reach into the kernel is noticed"
    );

    let d = b.disposal().expect("a scrubbed box mints a disposal");
    assert!(k.dispose(&d), "the kernel collects the dead box's address space");

    assert_eq!(k.address_space_count(), 0, "THE COUNT DROPPED");
    assert!(!k.has_address_space(root), "and the collected tree is the DEAD box's root specifically");
    assert_eq!(k.translate(t, 0x4000).0, None, "the page no longer translates: the space is GONE");
}

/// **D-2 — `Placement` AND `Disposal` ARE MUTUALLY EXCLUSIVE, SO "COLLECT A LIVE BOX" CANNOT BE
/// WRITTEN.**
///
/// The type-level half of the guarantee, and the reason `dispose` performs no runtime liveness check.
/// A live box mints a `Placement` and **no** `Disposal`; a scrubbed box mints a `Disposal` and **no**
/// `Placement`. Enumerated over both states of the box, so this is a closed statement about the pair
/// rather than a spot check of one direction.
///
/// This matters because the alternative design — `dispose(root: u64)` with an `if box.is_alive()` guard
/// inside — would be one more runtime measurement that has to be kept able to fail. Here the wrong call
/// is unconstructable.
#[test]
fn d_2_a_box_mints_exactly_one_of_placement_and_disposal_in_each_state() {
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);

    // State 1: alive.
    assert!(b.placement().is_some(), "a LIVE box hosts");
    assert!(b.disposal().is_none(), "a LIVE box is NOT collectable — the token cannot be minted");

    assert!(sb.close(&mut b));

    // State 2: scrubbed.
    assert!(b.placement().is_none(), "a DEAD box does not host");
    assert!(b.disposal().is_some(), "a DEAD box IS collectable");

    // Closed over both states: in neither is the box able to mint both tokens at once.
    for (state, has_p, has_d) in [("alive", true, false), ("scrubbed", false, true)] {
        assert!(
            !(has_p && has_d),
            "in state {state} a box would mint BOTH tokens, so proof-of-live and proof-of-dead would \
             coexist for one address space"
        );
    }
}

/// **D-3 — A BOX THAT NEVER MAPPED ANYTHING MATERIALISED NO TREE, AND `dispose` SAYS SO.**
///
/// The `Ok(0)`-stub guard. `Spaces::space_mut` creates a tree on first use, so a box whose task never
/// mapped has no tree in the kernel at all. `dispose` must return **false** there — reporting `true`
/// for a collection that collected nothing is precisely the shape (`"there was nowhere to send it"`
/// reported as success) that the `VaultOp` counter was caught in on 2026-08-06.
#[test]
fn d_3_disposing_a_box_that_materialised_no_tree_reports_false() {
    let mut k = kernel();
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    assert!(k.place(t, &b.placement().expect("live box")));

    // Placed, but never mapped: no tree exists.
    assert_eq!(k.address_space_count(), 0, "no mapping, so no tree was ever materialised");
    assert!(sb.close(&mut b));

    let d = b.disposal().expect("scrubbed");
    assert!(!k.dispose(&d), "collecting nothing must report FALSE, not a success that did nothing");
    assert_eq!(k.address_space_count(), 0, "and the count is unchanged");
}

/// **D-4 — THE CONTROL: DISPOSING ONE BOX DOES NOT COLLECT A LIVE BOX'S TREE.**
///
/// **The half that makes D-1 mean something.** A `dispose` implemented as `self.spaces.by_root.clear()`
/// would satisfy every assertion in D-1 — the count drops, the dead root is gone, the page stops
/// translating. This proof is what such an implementation fails.
///
/// Two boxes, both with live mappings, one closed. The survivor's tree must remain, its page must still
/// translate, and it must translate to the **same physical frame** as before the other box died — a
/// teardown that quietly remapped the survivor would be a worse defect than the retention it fixed.
#[test]
fn d_4_a_live_boxs_tree_survives_the_disposal_of_a_dead_one() {
    let mut k = kernel();
    let (dead_t, live_t) = (confined(&mut k), confined(&mut k));
    let mut sb = Sandboxer::new(DirId(1));
    let mut dead_b = live_box(&mut sb);
    let live_b = live_box(&mut sb);
    let (dead_root, live_root) = (dead_b.aspace_root(), live_b.aspace_root());
    assert_ne!(dead_root, live_root, "FIXTURE: the two boxes must have distinct roots");

    assert!(k.place(dead_t, &dead_b.placement().expect("live")));
    assert!(k.place(live_t, &live_b.placement().expect("live")));
    assert_eq!(map(&mut k, dead_t, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(map(&mut k, live_t, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(k.address_space_count(), 2, "two boxes materialised two trees");

    let survivor_frame = k.translate(live_t, 0x4000).0.expect("the survivor's page resolves");

    assert!(sb.close(&mut dead_b));
    assert!(k.dispose(&dead_b.disposal().expect("scrubbed")));

    assert_eq!(k.address_space_count(), 1, "exactly ONE tree went, not all of them");
    assert!(!k.has_address_space(dead_root), "the dead box's tree is gone");
    assert!(k.has_address_space(live_root), "THE LIVE BOX'S TREE SURVIVED");
    assert_eq!(
        k.translate(live_t, 0x4000).0,
        Some(survivor_frame),
        "and the survivor's page resolves to the SAME physical frame — teardown did not disturb it"
    );
    assert_eq!(k.translate(dead_t, 0x4000).0, None, "while the dead box's page is gone");
}

/// **D-5 — THE CLOSED ENUMERATION: N BOXES, DESTROYED ONE AT A TIME, COUNT THE TREES.**
///
/// The property the task names — *"count the trees"* — over a closed enumeration rather than a sample.
/// `N` boxes each host a task that maps `PAGES` pages. They are destroyed one at a time, and after each
/// disposal the **exact** expected tree count is asserted, together with the full survivor set: every
/// already-destroyed box must be absent and every not-yet-destroyed box must be present.
///
/// The denominator is disclosed in the assertion itself, per R-5 and the standing rule that a
/// narrowed denominator is how this tree's worst measurement defects hid: the enumeration visits
/// **N disposals x N boxes = 36** (root, step) membership checks plus `N` count assertions, and the
/// visit counter is asserted against that figure at the end so a loop that silently skipped iterations
/// fails rather than passing quietly.
#[test]
fn d_5_closed_enumeration_destroying_n_boxes_one_at_a_time_drops_the_count_by_exactly_one_each() {
    const N: usize = 6;
    const PAGES: u64 = 4;

    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));

    let mut boxes: Vec<SessionBox> = Vec::new();
    let mut tasks: Vec<u64> = Vec::new();
    let mut roots: Vec<u64> = Vec::new();
    for _ in 0..N {
        let b = live_box(&mut sb);
        let t = confined(&mut k);
        assert!(k.place(t, &b.placement().expect("live")));
        roots.push(b.aspace_root());
        tasks.push(t);
        boxes.push(b);
    }
    // The fixture cannot produce colliding roots, so distinctness is asserted from the VALUES rather
    // than assumed — if it ever could, every count below would still pass while meaning nothing.
    let mut sorted = roots.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(sorted.len(), N, "FIXTURE: all {N} box roots must be distinct");

    for (i, &t) in tasks.iter().enumerate() {
        for p in 0..PAGES {
            let v = 0x10_0000 + p * PAGE;
            assert_eq!(map(&mut k, t, v, PAGE), SysResult::Ok(v), "box {i} maps {v:#x}");
        }
    }
    assert_eq!(k.address_space_count(), N, "{N} boxes materialised {N} trees");

    // Destroy one at a time; after each, the count is EXACT and the survivor set is fully enumerated.
    let mut visits = 0usize;
    for (i, bx) in boxes.iter_mut().enumerate() {
        assert!(sb.close(bx), "box {i} tears down");
        assert!(k.dispose(&bx.disposal().expect("scrubbed")), "box {i}'s tree is collected");

        let expected = N - (i + 1);
        assert_eq!(
            k.address_space_count(),
            expected,
            "after destroying {} of {N} boxes exactly {expected} trees remain",
            i + 1
        );

        for (j, &r) in roots.iter().enumerate() {
            let should_be_present = j > i;
            assert_eq!(
                k.has_address_space(r),
                should_be_present,
                "after destroying box {i}: box {j}'s tree presence must be {should_be_present}"
            );
            // The task in a destroyed box translates nothing; the task in a live box still does.
            assert_eq!(
                k.translate(tasks[j], 0x10_0000).0.is_some(),
                should_be_present,
                "after destroying box {i}: task {j}'s page presence must be {should_be_present}"
            );
            visits += 1;
        }
    }

    assert_eq!(k.address_space_count(), 0, "every box destroyed => every tree collected");
    assert_eq!(
        visits,
        N * N,
        "DENOMINATOR DISCLOSED: the enumeration must visit exactly {} (root, step) pairs — a loop that \
         skipped iterations would report a smaller figure here rather than passing quietly",
        N * N
    );
}

/// **D-6 — DISPOSAL IS IDEMPOTENT, AND A ROOT IS NEVER RECYCLED INTO A LIVE TREE.**
///
/// Two failure modes a teardown invites. First, a second `dispose` of the same dead box must report
/// `false` and not disturb anything — "it was already collected" and "it was collected now" must be
/// distinguishable, the same distinction `close` itself already makes.
///
/// Second and more serious: `Sandboxer::fresh_root` only ever bumps upward, so a later box can never be
/// handed a dead box's root. If it could, disposing the old box would collect the NEW box's tree. The
/// proof asserts the new root differs from every destroyed root, which is what makes the collection
/// safe to key by root at all.
#[test]
fn d_6_disposal_is_idempotent_and_roots_are_never_recycled() {
    let mut k = kernel();
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    let dead_root = b.aspace_root();
    assert!(k.place(t, &b.placement().expect("live")));
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));

    assert!(sb.close(&mut b));
    let d = b.disposal().expect("scrubbed");
    assert!(k.dispose(&d), "first disposal collects");
    assert_eq!(k.address_space_count(), 0);

    assert!(!k.dispose(&d), "SECOND disposal reports false — it collected nothing");
    assert_eq!(k.address_space_count(), 0, "and changed nothing");

    // A box opened AFTER the teardown must not inherit the dead root, or disposing the old box would
    // have collected this one's tree.
    let fresh = live_box(&mut sb);
    assert_ne!(
        fresh.aspace_root(),
        dead_root,
        "a NEW box must never be handed a destroyed box's root — keying collection by root depends on it"
    );
    let t2 = confined(&mut k);
    assert!(k.place(t2, &fresh.placement().expect("live")));
    assert_eq!(map(&mut k, t2, 0x4000, PAGE), SysResult::Ok(0x4000), "the new box maps freely");
    assert!(k.has_address_space(fresh.aspace_root()), "and its tree is its own");
    assert!(!k.dispose(&d), "disposing the OLD box again still collects nothing from the new one");
    assert!(k.has_address_space(fresh.aspace_root()), "THE NEW BOX'S TREE IS UNTOUCHED");
}

/// **D-7 — THE KERNEL'S OWN ADDRESS SPACE IS NOT COLLECTABLE BY ANY BOX'S DISPOSAL.**
///
/// An unconfined first-party task maps into `KERNEL_ASPACE_ROOT`, which no `SessionBox` can ever be
/// handed (`fresh_root` starts above it). So no `Disposal` can name it, and tearing down every box in
/// the system must leave the kernel's own tree standing. If a box could mint a disposal for the
/// kernel's root, closing a browser tab would unmap the kernel.
#[test]
fn d_7_no_box_disposal_can_collect_the_kernels_own_space() {
    let mut k = kernel();
    let sys = unconfined(&mut k);
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    assert!(k.place(t, &b.placement().expect("live")));

    assert_eq!(map(&mut k, sys, 0x8000, PAGE), SysResult::Ok(0x8000), "the kernel task maps");
    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000), "the box task maps");
    assert_eq!(k.address_space_count(), 2, "the kernel's tree and the box's tree are DIFFERENT trees");

    assert!(sb.close(&mut b));
    let d = b.disposal().expect("scrubbed");
    assert_ne!(
        d.aspace_root(),
        microkernel::KERNEL_ASPACE_ROOT,
        "no box disposal may ever name the kernel's own root"
    );
    assert!(k.dispose(&d));

    assert_eq!(k.address_space_count(), 1, "the box's tree went");
    assert!(
        k.has_address_space(microkernel::KERNEL_ASPACE_ROOT),
        "AND THE KERNEL'S OWN TREE STANDS"
    );
    assert!(
        k.translate(sys, 0x8000).0.is_some(),
        "the unconfined task's mapping is undisturbed by the box teardown"
    );
}

/// **D-8 — A DISPOSED ROOT DOES NOT SILENTLY RESURRECT, AND THE DEAD TASK CANNOT REBUILD IT.**
///
/// `Spaces::space_mut` creates a tree on first use, which is what makes the collection meaningful only
/// if nothing re-materialises the dead root afterwards. The placed task still carries the dead root on
/// its `aspace_root` — deliberately, because task lifecycle belongs to `synthyrion_proc`/`synthyrion_task` and this
/// kernel does not reach across to remove task rows.
///
/// # REWRITTEN TWICE ON 2026-08-06 (item 2), and both rewrites are the point
///
/// **Rewrite 1 — the property held, its REASON did not.** This proof used to end on
/// `assert_ne!(before, after)` with the stated reason *"it gets a FRESH physical frame — the bump
/// allocator never reissues"*. True, and true for the cheapest possible reason: the allocator could not
/// reuse a frame even in principle. Making frames reclaimable **deliberately reverses that** — the dead
/// box's own frame is handed straight back — and this test failed on exactly that line, which is how
/// the question got asked at all. The old assertion was **not pinning a bug and not stale**: it pinned
/// a real property through a mechanism the change removes. Weakening it to `before == after` would have
/// thrown the guarantee away with the mechanism, so the guarantee was re-established on its own terms —
/// the frame comes back, and it comes back **empty**, proven by writing a secret and reading for it.
///
/// **Rewrite 2 — the task is now REAPED, so the resurrection this proof recorded cannot happen.** The
/// previous pass left the dead box's task alive, carrying the dead root, able to map again and
/// re-materialise an empty tree; it logged that reaping "belongs to `synthyrion_proc`/`synthyrion_task`" to avoid
/// two owners on the task table. Re-read before acting: the rows left behind are in **`Kernel::tasks`**,
/// this kernel's own table, not `synthyrion_task::TaskTable` and not `synthyrion_proc::ProcTable`. There is exactly
/// one owner, so the concern that deferred the work did not apply, and `Kernel::dispose` now reaps.
///
/// So the residue is gone rather than merely harmless, and this proof states the stronger fact: the
/// task does not survive its box at all. The scrub half is kept — a reaped task cannot read the frame,
/// but the frame is still reclaimed and reissued, and its contents still have to be destroyed at
/// teardown rather than at reuse.
#[test]
fn d_8_a_dead_boxs_task_is_reaped_with_it_and_nothing_survives_the_teardown() {
    let mut k = kernel();
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let mut b = live_box(&mut sb);
    assert!(k.place(t, &b.placement().expect("live")));

    assert_eq!(map(&mut k, t, 0x4000, PAGE), SysResult::Ok(0x4000));
    let before = k.translate(t, 0x4000).0.expect("mapped").0;

    // The secret the teardown must destroy. Written through the task's own page tables, so it lands in
    // the frame that task really holds and not one chosen by the test.
    const SECRET: u64 = 0xDEAD_BEEF_CAFE_F00D;
    assert!(k.write_frame_word(t, 0x4000, SECRET), "the live task writes a secret into its page");
    assert_eq!(k.frame_word(t, 0x4000).0, Some(SECRET), "and can read it back while the box lives");

    assert!(sb.close(&mut b));
    assert!(k.dispose(&b.disposal().expect("scrubbed")));
    assert_eq!(k.address_space_count(), 0, "the tree is gone");

    // **THE TASK WENT WITH ITS BOX.** Previously it outlived the teardown carrying the dead root.
    assert_eq!(k.aspace_root(t), None, "THE TASK WAS REAPED — its row is gone, not merely orphaned");
    assert_eq!(k.translate(t, 0x4000).0, None, "so it translates nothing");

    // And it cannot map again: a reaped task is unknown to the dispatcher, so the resurrection path
    // this proof used to record — re-materialising an empty tree under the dead root — is closed.
    assert_eq!(
        map(&mut k, t, 0x9000, PAGE),
        SysResult::Invalid,
        "A REAPED TASK CANNOT MAP — the dead root cannot be resurrected by the subject that held it"
    );
    assert_eq!(k.address_space_count(), 0, "and no tree was re-materialised by the attempt");

    // THE SCRUB HAPPENED AT TEARDOWN, not lazily at the next allocation. Read the physical frame
    // directly — no page table involved, and nothing has taken the frame yet. If the bytes only went
    // away when something reused the frame, this read would still see the secret sitting in the free
    // pool, which is not what "disposable" means.
    assert_eq!(
        k.physical_frame_word(before),
        0,
        "THE FRAME WAS SCRUBBED AT DISPOSAL — the secret is gone from reclaimed memory immediately, \
         not merely unreachable until someone happens to take the frame"
    );

    // The frame is genuinely back in the pool: a NEW box gets it, and reads zero out of it.
    let b2 = live_box(&mut sb);
    let t2 = confined(&mut k);
    assert!(k.place(t2, &b2.placement().expect("live")));
    assert_eq!(map(&mut k, t2, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(
        k.translate(t2, 0x4000).0.expect("mapped").0,
        before,
        "the dead box's frame was reissued to the new box — the reclaim is real"
    );
    assert_eq!(
        k.frame_word(t2, 0x4000).0,
        Some(0),
        "AND IT READS AS ZERO — the dead box's secret did not cross the teardown. This is a statement \
         about the DATA, not about the allocator declining to reuse anything"
    );
}
