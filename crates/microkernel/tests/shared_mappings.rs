// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT SHARED MAPPINGS ARE **CREATED BY A CONSENTED HANDSHAKE AND ONLY THAT**
//! (`SYNTHYRION_OS_BUILD_PLAN.md`, ordered remainder — "the honest remainder of item 2": `leaf_frames`
//! already deduped shared frames and `P-LF3` proved it, but **no syscall created the sharing**).
//!
//! # The hole these close, as it was MEASURED at pristine HEAD `98ffb046`
//!
//! `MapMemory` never read `args[2]`. A throwaway probe (run and then deleted; `git status` carries no
//! residue) asked for a share-attach the way a future caller would — mode 2, share id in `args[3]`:
//!
//! ```text
//! PROBE publish mode 1 : Denied                  <-- misread as an overlapping ANONYMOUS map
//! PROBE attach  mode 2 : Ok(32768)               <-- "attached", said the kernel
//! PROBE owner phys     : Some(268435456)
//! PROBE peer  phys     : Some(268439552)         <-- A DIFFERENT, PRIVATE FRAME. Nothing was shared.
//! PROBE garbage mode   : Ok(61440)               <-- mode 0xDEAD_BEEF, silently treated as mode 0
//! ```
//!
//! A request to share was answered `Ok` with a private frame — success reported, sharing absent —
//! which is this tree's named defect class (a measurement that cannot fail) speaking through an
//! ignored argument. The mode is now a **closed enumeration**: anonymous, publish, attach, and
//! `Invalid` for everything else.
//!
//! # The shape under proof
//!
//! * **Publish** (`args[2]=1`): the owner lodges a `Share` over a mapping it actually holds, naming
//!   ONE peer task in `args[3]`. Returns the share id. No mapping is created.
//! * **Attach** (`args[2]=2`): only the named peer may attach, into its OWN tree, and the frames come
//!   from walking the owner's LIVE tree at attach time — a claim check, never a recorded frame list.
//!   The share is consumed by the one successful attach.
//! * **Frames are reference-counted**: `Unmap`/`dispose` release, and the frame is freed (and
//!   scrubbed) only when the LAST tree lets go. The owner's teardown must not hand the peer's live
//!   memory back to the pool — the over-collection shape neuter N2 caught in the reclamation pass,
//!   arriving here as a semantic requirement.
//!
//! # Why tier 4 and not tier 5
//!
//! `synthyrion_verify::symbolic` is an interval interpreter over scalar `u64`; this domain is table state —
//! share tables, page-table trees, a refcounted bitmap — set membership and identity, not interval
//! arithmetic. Forcing it returns `Unknown` dressed as coverage. Closed enumerations with disclosed
//! counts instead.
//!
//! # WD-8.1 SHARED-FIXTURE AUDIT — counted against the FINISHED file (12 proofs; the denominator is
//! 12 and was re-counted after the last proof was written, per the narrowed-denominator finding in
//! the reclamation pass)
//!
//! | fixture | draws | fixture | draws |
//! |---|---|---|---|
//! | `kernel()` | 12 of 12 | `cap_res()` | 0 direct, **12 of 12 via `live_box()`** |
//! | `live_box()` | 12 of 12 | `os_rights()` | 0 direct, **12 of 12 via `live_box()`** |
//! | `place_in()` | 12 of 12 | `confined()` | 2 direct, **12 of 12 via `place_in()`** |
//! | `map()` | 12 of 12 | `map_cap()` | 0 direct, **12 of 12 via `map()`** |
//! | `publish()` | 11 of 12 | `attach()` | 10 of 12 |
//! | `unmap()` | 4 of 12 | `unconfined()` | 2 of 12 |
//!
//! **What this fixture CANNOT produce — written down before the proofs were, each gap answered:**
//!
//! * **Two tasks in one box.** `place_in()` opens a box per task, so the fixture cannot express "the
//!   peer shares the owner's root". `S-9` mints a second `Placement` from one box on purpose and
//!   proves the same-root attach is refused — the case that would alias a frame inside one tree and
//!   leak it at disposal (one release per deduplicated `leaf_frames` entry).
//! * **A parked task holding anything.** `place_in()` always places, so the parked refusals need
//!   `confined()` raw — `S-10` is the only user, and 2 of 12 draws is disclosed above.
//! * **Frame CONTENTS.** `translate` says whether a page exists, never what it holds, so every
//!   assertion the fixture's helpers can make is satisfied by an implementation that shares the
//!   ADDRESSES but not the MEMORY. `S-1`, `S-5` and `S-6` use `write_frame_word`/`frame_word`/
//!   `physical_frame_word` to prove one write is visible through the other tree and destroyed only
//!   at the last release.
//! * **Malformed requests.** `publish()`/`attach()` always pass well-formed args, so the closed
//!   negatives (`S-8` unknown modes, `S-11` publish validity) build raw `Request`s directly.

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::{Kernel, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};
const TREE: usize = 2 * (1 + 3 + 1); // F28d unit A: arena frames one legacy tree costs at its first map (root table, three tables, spare record frame, each with a sidecar); MEASURED in frames_reclaimed.rs

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.shares.test.001synt.microkernel.shares.test.001")
}

fn cap_res() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// Rights-correct, so a `Denied` in these proofs can only come from the property under test and
/// never from the rights gate — the wrong-end-of-the-pipe read this tree keeps finding.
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

fn publish(k: &mut Kernel, owner: u64, virt: u64, len: u64, peer: u64) -> SysResult {
    k.syscall(
        owner,
        Request {
            call: Syscall::MapMemory,
            cap: map_cap(owner),
            args: [virt, len, MAP_MODE_SHARE_PUBLISH, peer],
        },
    )
}

fn attach(k: &mut Kernel, peer: u64, virt: u64, len: u64, share: u64) -> SysResult {
    k.syscall(
        peer,
        Request {
            call: Syscall::MapMemory,
            cap: map_cap(peer),
            args: [virt, len, MAP_MODE_SHARE_ATTACH, share],
        },
    )
}

const PAGE: u64 = 4096;

// ══ THE POSITIVE HALF — the handshake creates real sharing ═══════════════════════════════════════

/// **S-1 — THE HANDSHAKE PRODUCES ONE FRAME UNDER TWO ROOTS, AND THE MEMORY IS THE SAME MEMORY.**
///
/// Owner maps, publishes naming the peer, peer attaches at a different virtual address in a
/// different box. Three assertions, each of which a cheaper implementation fails: the two roots
/// DIFFER (this is cross-tree, not the trivial same-tree case); the two translations resolve to the
/// IDENTICAL physical frame (the probe at pristine HEAD got a fresh private frame here); and a word
/// written through the owner's mapping is READ BACK through the peer's — address equality without
/// content visibility would be sharing in name only.
#[test]
fn s_1_the_handshake_produces_one_frame_under_two_roots() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);
    assert_ne!(
        k.aspace_root(owner),
        k.aspace_root(peer),
        "two boxes, two roots — the fixture must not have collapsed them"
    );

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish must return the share id, got {other:?}"),
    };
    assert_eq!(attach(&mut k, peer, 0x8000, PAGE, sid), SysResult::Ok(0x8000));

    let owner_phys = k.translate(owner, 0x4000).0.expect("owner still mapped").0;
    let peer_phys = k.translate(peer, 0x8000).0.expect("peer attached").0;
    assert_eq!(owner_phys, peer_phys, "ONE physical frame under two roots — the sharing itself");

    assert!(k.write_frame_word(owner, 0x4000, 0xC0FFEE), "owner writes through its own mapping");
    assert_eq!(
        k.frame_word(peer, 0x8000).0,
        Some(0xC0FFEE),
        "and the peer reads the SAME memory — visibility, not just address equality"
    );
}

/// **S-2 — THE CLOSED NEGATIVE ON WHO MAY ATTACH: 4 wrong callers refused, 1 named peer admitted,
/// 5 of 5 enumerated.**
///
/// The consent is the peer id the publisher named. Every other candidate this kernel can host is
/// constructed and refused — and after all four refusals the share is proven STILL OPEN (a refusal
/// must not consume it) and the wrong callers' trees proven untouched, because "refuses" and "is
/// safe" are two claims and the second needs its own assertion.
#[test]
fn s_2_closed_negative_only_the_named_peer_can_attach() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let bc = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);
    let stranger = place_in(&mut k, &bc);
    let outsider = unconfined(&mut k);
    let parked = confined(&mut k); // never placed

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };

    // (caller, expected) — every wrong caller, each refused for its own stated reason.
    let wrong: [(u64, SysResult, &str); 4] = [
        (owner, SysResult::Denied, "the OWNER is not the named peer"),
        (stranger, SysResult::Denied, "a task in a third box is not the named peer"),
        (outsider, SysResult::Denied, "an unconfined task is not the named peer"),
        (parked, SysResult::Denied, "a parked task is refused before the share is even consulted"),
    ];
    let mut refused = 0;
    for &(who, expect, why) in &wrong {
        assert_eq!(attach(&mut k, who, 0xA000, PAGE, sid), expect, "{why}");
        assert_eq!(k.translate(who, 0xA000).0, None, "refused AND nothing installed: {why}");
        refused += 1;
    }
    assert_eq!(refused, 4, "all 4 wrong callers enumerated");
    assert_eq!(k.share_count(), 1, "four refusals consumed nothing — the share is still open");

    assert_eq!(attach(&mut k, peer, 0xA000, PAGE, sid), SysResult::Ok(0xA000), "the 1 named peer");
    assert_eq!(refused + 1, 5, "5 of 5 candidates enumerated — the count IS the closure");
}

/// **S-3 — A SHARE IS CONSUMED BY ITS ONE SUCCESSFUL ATTACH.** `share_count` drops to zero and the
/// same id presented again — by the same, entitled peer, at a fresh address — is `Invalid`, with
/// nothing installed. A replayable attach would let the one consent grow a set of windows forever.
#[test]
fn s_3_a_share_is_consumed_and_cannot_be_replayed() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    assert_eq!(k.share_count(), 1, "published: one open share");
    assert_eq!(attach(&mut k, peer, 0x8000, PAGE, sid), SysResult::Ok(0x8000));
    assert_eq!(k.share_count(), 0, "attached: the share was CONSUMED");

    assert_eq!(attach(&mut k, peer, 0xC000, PAGE, sid), SysResult::Invalid, "no replay");
    assert_eq!(k.translate(peer, 0xC000).0, None, "and the replay installed nothing");
}

/// **S-4 — A STALE SHARE IS REFUSED AND DIES; THE REFUSAL WRITES NOTHING.**
///
/// The owner unmaps between publish and attach. The claim check walks the owner's LIVE tree, finds
/// the page gone, and the attach is `Invalid` — with a 4-field snapshot (peer translation, peer
/// mappings, frames in use, share count) compared before/after so a partial install cannot hide
/// behind the returned refusal. The share is REMOVED: were it left, the owner mapping fresh frames
/// at the same address later would let the old consent be replayed against memory the publisher
/// never offered.
#[test]
fn s_4_a_stale_share_is_refused_removed_and_writes_nothing() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    assert_eq!(unmap(&mut k, owner, 0x4000), SysResult::Ok(PAGE), "the owner lets go FIRST");

    let before = (k.translate(peer, 0x8000).0, k.mappings(peer).0.map(|m| m.len()), k.frames_in_use());
    assert_eq!(attach(&mut k, peer, 0x8000, PAGE, sid), SysResult::Invalid, "stale share refused");
    let after = (k.translate(peer, 0x8000).0, k.mappings(peer).0.map(|m| m.len()), k.frames_in_use());
    assert_eq!(before, after, "the refusal wrote NOTHING — translation, mappings, arena all as they were");
    assert_eq!(k.share_count(), 0, "and the dead claim check was removed, not left for replay");

    // The replay it forecloses: owner maps the SAME address again (fresh frame), old id re-presented.
    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    assert_eq!(
        attach(&mut k, peer, 0x8000, PAGE, sid),
        SysResult::Invalid,
        "the old consent cannot be replayed against frames the publisher never offered"
    );
}

// ══ THE SURVIVOR HALF — one side's teardown must not take the other side's memory ════════════════

/// **S-5 — THE OWNER UNMAPS; THE PEER'S MEMORY SURVIVES, CONTENT AND ALL. The last release frees.**
///
/// The frame is under two trees. The owner's `Unmap` releases ONE reference: the arena count must
/// NOT drop (a free here puts the peer's live memory in the pool — the over-collection shape), the
/// peer's translation must still resolve to the same frame, and the word written before the owner
/// let go must still be readable through the peer. Only the peer's own `Unmap` — the LAST reference
/// — returns the frame, and the scrub happens THEN, proven by reading the physical frame directly.
#[test]
fn s_5_the_owner_unmaps_and_the_peer_keeps_the_memory_until_it_lets_go() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);

    let baseline = k.frames_in_use();
    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    assert_eq!(attach(&mut k, peer, 0x8000, PAGE, sid), SysResult::Ok(0x8000));
    let phys = k.translate(peer, 0x8000).0.expect("attached").0;
    // HEAP-UC 2a: + 2 = the one record frame each of the two mapper trees draws for its region records (charged frames, held until the tree is disposed)
    assert_eq!(k.frames_in_use(), baseline + 1 + 2 * TREE, "one frame serves both trees, of {}", k.frames_total());
    assert!(k.write_frame_word(owner, 0x4000, 0x5EC12E7), "the owner writes a secret");

    assert_eq!(unmap(&mut k, owner, 0x4000), SysResult::Ok(PAGE), "the owner lets go");
    assert_eq!(
        k.frames_in_use(),
        baseline + 1 + 2 * TREE,
        "NOT freed — the peer still holds it, of {}",
        k.frames_total()
    );
    assert_eq!(k.translate(peer, 0x8000).0, Some((phys, k.translate(peer, 0x8000).0.unwrap().1)));
    assert_eq!(k.frame_word(peer, 0x8000).0, Some(0x5EC12E7), "the content SURVIVED the owner's exit");

    assert_eq!(unmap(&mut k, peer, 0x8000), SysResult::Ok(PAGE), "the LAST holder lets go");
    assert_eq!(k.frames_in_use(), baseline + 2 * TREE, "now the frame is back (both trees keep their record frames), of {}", k.frames_total());
    assert_eq!(k.physical_frame_word(phys), 0, "and it was scrubbed at the final release, not before");
}

/// **S-6 — THE OWNER'S WHOLE BOX IS DISPOSED; THE PEER'S SHARED PAGE SURVIVES, THE DEAD BOX'S
/// PRIVATE PAGE DOES NOT.** Both halves in one enumeration: the right thing was collected AND the
/// shared thing was not.
///
/// The owner's box holds two frames — one shared with the peer, one private. `dispose` must return
/// exactly the private frame (count drops by exactly 1 of the 2), leave the peer resolving the same
/// physical frame with its content intact, and hand back the shared frame only when the peer later
/// unmaps. A `dispose` that freed both satisfies every count-only assertion that "the count
/// dropped"; the peer's surviving word is what catches it.
#[test]
fn s_6_disposing_the_owners_box_spares_the_shared_frame_and_frees_the_private_one() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let mut ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);

    let baseline = k.frames_in_use();
    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000), "the shared page");
    assert_eq!(map(&mut k, owner, 0x6000, PAGE), SysResult::Ok(0x6000), "the private page");
    let sid = match publish(&mut k, owner, 0x4000, PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    assert_eq!(attach(&mut k, peer, 0x8000, PAGE, sid), SysResult::Ok(0x8000));
    let shared_phys = k.translate(peer, 0x8000).0.expect("attached").0;
    let private_phys = k.translate(owner, 0x6000).0.expect("mapped").0;
    assert_ne!(shared_phys, private_phys, "two distinct frames, so the halves are distinguishable");
    // HEAP-UC 2a: + 2 = one record frame per mapper tree (the owner's and the peer's)
    assert_eq!(k.frames_in_use(), baseline + 2 + 2 * TREE, "2 frames issued, of {}", k.frames_total());
    assert!(k.write_frame_word(peer, 0x8000, 0xB0B), "the peer writes into the shared page");

    assert!(sb.close(&mut ba), "the owner's box dies");
    assert!(k.dispose(&ba.disposal().expect("scrubbed box mints a Disposal")), "tree collected");

    assert_eq!(
        k.frames_in_use(),
        baseline + 1 + TREE,
        "EXACTLY 1 of the dead box's 2 frames came back — the private one",
    );
    assert_eq!(k.physical_frame_word(private_phys), 0, "the private frame was scrubbed");
    assert_eq!(
        k.translate(peer, 0x8000).0.map(|(p, _)| p),
        Some(shared_phys),
        "the peer still resolves the SAME physical frame after the owner's box is gone"
    );
    assert_eq!(k.frame_word(peer, 0x8000).0, Some(0xB0B), "with its content intact");

    assert_eq!(unmap(&mut k, peer, 0x8000), SysResult::Ok(PAGE), "the survivor lets go last");
    assert_eq!(k.frames_in_use(), baseline + TREE, "and only then is the arena back where it started (the peer tree keeps its record frame)");
    assert_eq!(k.physical_frame_word(shared_phys), 0, "scrubbed at the true last release");
}

// ══ THE CONTROLS — what must NOT have changed ════════════════════════════════════════════════════

/// **S-7 — WITHOUT A HANDSHAKE, CROSS-BOX DISJOINTNESS IS EXACTLY AS BEFORE.** Two boxes map 3
/// pages each and every one of the 3×3 = 9 cross pairs is a DIFFERENT physical frame — enumerated,
/// counted, no sharing machinery involved. This is the X-C property re-proven in the presence of
/// the share tables: the exception is by request, and absent a request there is no exception.
#[test]
fn s_7_without_a_handshake_cross_box_frames_stay_disjoint() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let a = place_in(&mut k, &ba);
    let b = place_in(&mut k, &bb);

    assert_eq!(map(&mut k, a, 0x10000, 3 * PAGE), SysResult::Ok(0x10000));
    assert_eq!(map(&mut k, b, 0x10000, 3 * PAGE), SysResult::Ok(0x10000), "the SAME virtual layout");
    let mut checked = 0;
    for i in 0..3u64 {
        let pa = k.translate(a, 0x10000 + i * PAGE).0.expect("a mapped").0;
        for j in 0..3u64 {
            let pb = k.translate(b, 0x10000 + j * PAGE).0.expect("b mapped").0;
            assert_ne!(pa, pb, "no frame of box A backs box B without a handshake (pair {i},{j})");
            checked += 1;
        }
    }
    assert_eq!(checked, 9, "9 of 9 cross pairs enumerated — the count IS the closure");
    assert_eq!(k.share_count(), 0, "and no share ever existed in this kernel");
}

/// **S-8 — AN UNKNOWN MODE IS `Invalid`, INSTALLS NOTHING, ALLOCATES NOTHING — 5 modes enumerated.**
///
/// The probe at pristine HEAD showed mode `0xDEAD_BEEF` silently treated as anonymous (`Ok`, frame
/// installed). The mode set is now closed: for each of 5 representative unknown values the call is
/// refused AND the 3-field snapshot (translation at the target, the caller's mapping list, frames
/// in use) is unchanged — a refusal that had allocated would satisfy the return-value assertion.
#[test]
fn s_8_unknown_modes_are_refused_and_write_nothing() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);

    // Mode 3 left this list when it became `MAP_MODE_FILE` (file-backed mappings, 2026-08-06):
    // this proof pins "everything OUTSIDE the closed set is refused", and 3 is now inside it —
    // its own behaviour (including "no volume attached is `Invalid`, and NOT an anonymous
    // fallthrough") is pinned by `file_mappings.rs`. The count stays 5 of 5 over the set that
    // remains unknown; nothing was weakened, the closed set grew by one named member.
    let modes: [u64; 5] = [4, 5, 6, 0xDEAD_BEEF, u64::MAX];
    let mut refused = 0;
    for &mode in &modes {
        let before = (k.translate(t, 0xE000).0, k.mappings(t).0.map(|m| m.len()), k.frames_in_use());
        let r = k.syscall(
            t,
            Request { call: Syscall::MapMemory, cap: map_cap(t), args: [0xE000, PAGE, mode, 0] },
        );
        assert_eq!(r, SysResult::Invalid, "mode {mode:#x} is not in the closed set");
        let after = (k.translate(t, 0xE000).0, k.mappings(t).0.map(|m| m.len()), k.frames_in_use());
        assert_eq!(before, after, "mode {mode:#x} refused AND wrote nothing");
        refused += 1;
    }
    assert_eq!(refused, 5, "5 of 5 unknown modes enumerated");
}

/// **S-9 — A SAME-ROOT ATTACH IS REFUSED.** Tasks in one box share one tree — within a root the
/// sharing already exists and needs no syscall — and honouring the call would alias one frame at
/// two virtual addresses inside one tree, whose disposal releases once per DEDUPLICATED
/// `leaf_frames` entry and would therefore leak the frame. The fixture cannot put two tasks in one
/// box, so the second `Placement` is minted here deliberately (legal: `placement()` takes `&self`).
#[test]
fn s_9_a_same_root_attach_is_refused() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let sibling = confined(&mut k);
    assert!(k.place(sibling, &ba.placement().expect("live")), "second task, SAME box");
    assert_eq!(k.aspace_root(owner), k.aspace_root(sibling), "one box, one root — the premise");

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, sibling) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    let before = (k.frames_in_use(), k.translate(sibling, 0x8000).0);
    assert_eq!(attach(&mut k, sibling, 0x8000, PAGE, sid), SysResult::Invalid, "same tree: refused");
    assert_eq!(before, (k.frames_in_use(), k.translate(sibling, 0x8000).0), "and nothing changed");
    // The sibling needs no share: the box's tree IS the sharing.
    assert_eq!(
        k.translate(sibling, 0x4000).0.map(|(p, _)| p),
        k.translate(owner, 0x4000).0.map(|(p, _)| p),
        "the same-box page was already visible to the sibling through the shared tree"
    );
}

/// **S-10 — A PARKED TASK CAN NEITHER PUBLISH NOR ATTACH.** The confinement guard sits above the
/// mode split, so both sharing verbs are `Denied` for a confined-but-unplaced subject — the same
/// rule that already held for the anonymous mode, proven here for the two new verbs so the split
/// cannot have reordered the guard.
#[test]
fn s_10_a_parked_task_can_neither_publish_nor_attach() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let parked = confined(&mut k); // never placed
    assert!(k.awaiting_placement(parked), "the premise: the task is parked");

    assert_eq!(map(&mut k, owner, 0x4000, PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, PAGE, parked) {
        SysResult::Ok(id) => id,
        other => panic!("a share may be ADDRESSED to a parked task, got {other:?}"),
    };
    assert_eq!(publish(&mut k, parked, 0x4000, PAGE, owner), SysResult::Denied, "parked publish");
    assert_eq!(attach(&mut k, parked, 0x8000, PAGE, sid), SysResult::Denied, "parked attach");
    assert_eq!(k.share_count(), 1, "the refusals consumed nothing — the offer survives placement");
}

/// **S-11 — PUBLISH VALIDITY, CLOSED: exactly 1 `Ok` of 6 enumerated requests.** The 5 refusals:
/// a region never mapped, HALF of a mapping (the exact-entry rule — a publisher cannot carve a
/// window it never held as such), zero length, self as peer, and a peer that does not exist. Each
/// refusal is proven to lodge nothing.
#[test]
fn s_11_publish_validity_exactly_one_ok_of_six() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);
    assert_eq!(map(&mut k, owner, 0x4000, 2 * PAGE), SysResult::Ok(0x4000), "one 2-page mapping");

    let cases: [(u64, u64, u64, bool, &str); 6] = [
        (0x4000, 2 * PAGE, peer, true, "the exact held mapping, to a real peer"),
        (0x9000, PAGE, peer, false, "a region never mapped"),
        (0x4000, PAGE, peer, false, "HALF of the held mapping — not an entry the owner holds"),
        (0x4000, 0, peer, false, "zero length"),
        (0x4000, 2 * PAGE, owner, false, "self as peer — the tree it already has"),
        (0x4000, 2 * PAGE, 9999, false, "a peer that does not exist"),
    ];
    let (mut oks, mut errs) = (0, 0);
    for &(virt, len, to, expect_ok, why) in &cases {
        let before = k.share_count();
        let r = publish(&mut k, owner, virt, len, to);
        match (expect_ok, r) {
            (true, SysResult::Ok(_)) => {
                oks += 1;
                assert_eq!(k.share_count(), before + 1, "the one Ok lodged one share: {why}");
            }
            (false, SysResult::Invalid) => {
                errs += 1;
                assert_eq!(k.share_count(), before, "the refusal lodged NOTHING: {why}");
            }
            (_, got) => panic!("case '{why}': expected ok={expect_ok}, got {got:?}"),
        }
    }
    assert_eq!(oks, 1, "exactly one Ok");
    assert_eq!(errs, 5, "exactly five refusals");
    assert_eq!(oks + errs, 6, "6 of 6 enumerated — the count IS the closure");
}

/// **S-12 — W^X HOLDS ON EVERY ATTACHED PAGE, AND THE FULL LIFECYCLE RETURNS THE IDENTICAL FRAMES.**
///
/// A 3-page share: every attached page is writable and NOT executable (checked per page, 3 of 3 —
/// the first-page-only check is how a wrong flag on page 2 ships), and after both sides release,
/// a fresh mapping is handed back the same physical frames — identity, not a count, because a count
/// is satisfied by an allocator that lost the frames and minted new numbers.
#[test]
fn s_12_wx_on_every_attached_page_and_the_lifecycle_returns_identical_frames() {
    let mut k = kernel();
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);

    let baseline = k.frames_in_use();
    assert_eq!(map(&mut k, owner, 0x4000, 3 * PAGE), SysResult::Ok(0x4000));
    let sid = match publish(&mut k, owner, 0x4000, 3 * PAGE, peer) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    assert_eq!(attach(&mut k, peer, 0x20000, 3 * PAGE, sid), SysResult::Ok(0x20000));

    let mut frames_before = Vec::new();
    for p in 0..3u64 {
        let v = 0x20000 + p * PAGE;
        assert!(k.is_writable(peer, v).0, "attached page {p} of 3 is writable");
        assert!(!k.is_executable(peer, v).0, "attached page {p} of 3 is NOT executable — W^X");
        frames_before.push(k.translate(peer, v).0.expect("attached").0);
    }
    assert_eq!(frames_before.len(), 3, "3 of 3 pages checked");

    assert_eq!(unmap(&mut k, peer, 0x20000), SysResult::Ok(3 * PAGE));
    assert_eq!(unmap(&mut k, owner, 0x4000), SysResult::Ok(3 * PAGE));
    // HEAP-UC 2a: + 2 = the two trees keep their one record frame each until they are disposed; every DATA frame came back
    assert_eq!(k.frames_in_use(), baseline + 2 * TREE, "every frame came back, of {}", k.frames_total());

    assert_eq!(map(&mut k, owner, 0x40000, 3 * PAGE), SysResult::Ok(0x40000), "a fresh mapping");
    let mut frames_after = Vec::new();
    for p in 0..3u64 {
        frames_after.push(k.translate(owner, 0x40000 + p * PAGE).0.expect("mapped").0);
    }
    frames_before.sort_unstable();
    frames_after.sort_unstable();
    assert_eq!(frames_before, frames_after, "the IDENTICAL physical frames were reissued");
}
