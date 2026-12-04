// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT `aspace_root` IS **CONSULTED**, NOT MERELY RECORDED (item 2), AND THAT
//! `VaultOp` **REACHES `keyvault`** (item 3). `SYNTHYRION_OS_BUILD_PLAN.md`, ordered remainder items 2 and 3.
//!
//! # The two holes these close, as they were measured at pristine HEAD `b763cce9`
//!
//! ## Item 2 — the root was a label, not a boundary
//!
//! `Kernel::place` wrote the box's `aspace_root` onto the task and **nothing read it to decide
//! anything.** `MapMemory` pushed `(virt, len)` onto a per-task `Vec` and consulted that same private
//! `Vec` for overlap; no page table existed anywhere in the crate. Three consequences, each MEASURED
//! before the change rather than argued:
//!
//! ```text
//! PROBE same-box      : a=Ok(16384) b=Ok(16384)      two tasks, ONE box, both map 0x4000, both Ok
//! PROBE different-box : a=Ok(16384) b=Ok(16384)      roots 65536 vs 69632 — identical answers
//! PROBE root-swap     : root1=65536 out1=Ok(32768)
//!                       root2=69632 out2=Ok(32768)   change the root, NOTHING changes
//! ```
//!
//! The third line is the definition of "recorded, not consulted": the return value **and** the
//! persisted state were bit-identical under a different root. A confinement whose boundary value can be
//! changed without changing behaviour is a label.
//!
//! The kernel now owns one real [`synthyrion_vmm::AddressSpace`] per distinct root and the persisting
//! syscalls act **in the space the task's root names**. The same probes after the change:
//!
//! ```text
//! PROBE same-box      : a=Ok(16384) b=Denied         one tree, so the second task is refused
//! PROBE LB same-root  : (Ok, Denied)   1 address space
//! PROBE LB diff-root  : (Ok, Ok)       2 address spaces
//! ```
//!
//! Change ONLY the root and the outcome changes. That is what makes the field load-bearing, and `X-D`
//! below is that exact comparison kept as a permanent proof.
//!
//! `synthyrion_vmm` is **paging arithmetic** — PTE bit encoding, the four 9-bit table indices, canonicality —
//! **not a virtual machine monitor.** The `mov cr3` and the writes into physical table frames remain
//! `synthyrion_hal`'s `unsafe`; what lands here is the logic those writes implement.
//!
//! ## Item 3 — `VaultOp` counted and reached nothing
//!
//! The arm was `t.vault_ops += 1; SysResult::Ok(t.vault_ops)`. It named the strongest gate in the tree
//! and called none of it. Worse, **two existing tests asserted `Ok(1..=3)` from a kernel with no vault
//! at all** — the counter could not fail, so "the operation succeeded" and "there was nowhere to send
//! it" were literally the same value. Those two tests were pinning the hole; both are corrected in
//! `syscall_confinement.rs` with the reason recorded inline rather than quietly edited.
//!
//! `VaultOp` now calls `keyvault::Vault::sign`, which verifies a [`synthyrion_capauth::SealedCap`] under the
//! vault's own authority **before any field of it is trusted**, then checks object/rights/key-kind, then
//! enforces the M-of-N **ML-DSA-87** approver quorum.
//!
//! ### The crypto floor at this seam — read to the derivation, not grepped
//!
//! The most recent serious finding in this tree was a MAC below the floor **inside the TCB** that a
//! word-boundary `grep` reported clean, because the token `hmac_sha256` never matched the rule entry
//! `sha256`. So every link on this path was read:
//!
//! | Link | Source | Construction | Verdict |
//! |---|---|---|---|
//! | cap MAC | `synthyrion_capauth/src/lib.rs:75` | `hmac_sha512(secret, msg)[..32]` | **at floor** (was `hmac_sha256` until 2026-08-05) |
//! | vault tag | `keyvault::keyed_mac` | `hmac_sha512(key, msg)[..TAG_LEN]` | **at floor** |
//! | vault enc key / SIV | `keyvault::enc_key`, `synth_iv` | `hmac_sha512(..)` full width, then narrowed | **at floor** |
//! | HMAC itself | `synthyrion_crypto::hmac_sha512` | `B = 128` (SHA-512's block, not SHA-256's 64), ipad/opad, inner then outer, RFC 4231 vector 1 | **real HMAC-SHA-512, not a rename** |
//! | approval authenticity | `keyvault::quorum_ok` | `synthyrion_mldsa::verify(..., APPROVAL_CONTEXT, ...)` — FIPS 204 ML-DSA-87 | **post-quantum** |
//!
//! Every derivation is computed at FULL 512-bit width and then truncated to its slot — never computed
//! narrow because the slot happened to be 32 bytes, which is the inversion `c442bebe` cleared from 20
//! boot-path sites. There is **no classical signature branch on this path**: the Ed25519 quorum was
//! removed 2026-08-02 and `synthyrion_crypto::ed25519` is not reached from `VaultOp` at all.
//!
//! # RED-WHEN-NEUTERED — the real guard, not an assertion
//!
//! Verified 2026-08-06, transcript in `SYNTHYRION_OS_BUILD_PLAN.md`. There is **no `debug_assert` anywhere on
//! either path**, deliberately: a `debug_assert` neuter compiles away in release and has already masked
//! one defect in this tree. Each neuter edits the *enforcing code*, and each probe was grepped out of
//! the file after writing and before running, so a neuter that silently no-ops aborts rather than
//! reporting green.

use synthyrion_vaultsvc::KernelVault;
use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, Syscall, SysResult};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{SessionBox, Sandboxer};
use microkernel::{Kernel, KERNEL_ASPACE_ROOT};

// ── The shared fixture. WD-8.1: state how many proofs draw on each item, because a fixture that
//    cannot express the failure keeps an entire suite green under a real defect. ──────────────────
//
// MEASURED over the 11 proofs in this file (counted, not estimated — an earlier draft of this comment
// carried guessed figures and they were wrong in both directions):
//
//   kernel()      10 of 11        confined()     7 of 11        map()         6 of 11
//   cap_res()      6 of 11        os_rights()    6 of 11        vault_cap()   4 of 11
//   unconfined()   3 of 11        two_boxes()    2 of 11        map_cap()     1 of 11 (direct)
//
// `map_cap` reads as 1 because 6 proofs reach it through the `map()` helper; the honest coupling for
// the capability shape is therefore 7 of 11, and it is stated that way rather than left to look small.
//
// **The fixture is deliberately unable to hide the properties under test.** `two_boxes` asserts the two
// roots DIFFER *before* returning them, so a `Sandboxer` change that handed out one root twice fails
// the fixture itself instead of silently making every isolation proof vacuous. `kernel()` builds a real
// `CapAuthority` from a real secret, and no fixture here stubs the vault, the address space, or the
// placement token — the three things the proofs are about. That is the shape WD-8.1 found missing in
// three crates measured on 2026-08-05, where an entire suite stayed green under a real defect because
// one fixture could not express the failure.
//
// The RED-when-neutered runs are the direct evidence this fixture CAN express failure: neuter 1 took
// 4 of these 11 red, neuter 2 took a different 3 red. A fixture that could not express the failures
// would have kept all 11 green under both.

fn kernel() -> Kernel {
    Kernel::with_secret(*b"synt.microkernel.aspace.test.001synt.microkernel.aspace.test.001")
}

fn cap_res() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// Rights-correct capabilities, so a `Denied` in these proofs can only come from the property under
/// test and never from the rights gate — the wrong-end-of-the-pipe read this tree keeps finding.
fn map_cap(obj: u64) -> Cap {
    Cap::new(ObjKind::Memory, obj, Rights::MAP)
}
fn vault_cap(obj: u64) -> Cap {
    Cap::new(ObjKind::Memory, obj, Rights::SIGN)
}

/// Two live boxes with **verified-distinct** roots. The assertion is inside the fixture on purpose:
/// if `Sandboxer` ever handed out one root twice, every cross-box proof below would still pass while
/// meaning nothing, and the failure would surface here instead.
fn two_boxes(sb: &mut Sandboxer) -> (SessionBox, SessionBox) {
    let a = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    let b = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert_ne!(a.aspace_root(), b.aspace_root(), "FIXTURE: distinct boxes must have distinct roots");
    (a, b)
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

// ══ ITEM 2 — `aspace_root` IS CONSULTED ═══════════════════════════════════════════════════════════

/// **X-A — THE KERNEL'S OWN SPACE CANNOT COLLIDE WITH A BOX'S, BY CONSTRUCTION.**
///
/// An unconfined task keeps `aspace_root == 0`, and `0` is the "nowhere" a parked task is held in, so
/// its mappings land in [`KERNEL_ASPACE_ROOT`]. That constant is only safe if no `SessionBox` can ever
/// be handed it. `Sandboxer::new` starts `next_root` at `0x1_0000` and `fresh_root` only bumps upward,
/// so every box root is `>= 0x1_0000`. **This proof pins that floor**: a future change to `next_root`
/// that dropped it to or below `KERNEL_ASPACE_ROOT` fails here rather than silently merging the
/// kernel's address space with a sandbox's.
#[test]
fn x_a_the_kernel_space_is_below_every_box_root_that_sandboxer_can_mint() {
    let mut sb = Sandboxer::new(DirId(1));
    let mut lowest = u64::MAX;
    for _ in 0..16 {
        let b = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
        lowest = lowest.min(b.aspace_root());
    }
    assert!(
        lowest > KERNEL_ASPACE_ROOT,
        "every box root must be strictly above the kernel's own space; lowest minted = {lowest:#x}, \
         KERNEL_ASPACE_ROOT = {KERNEL_ASPACE_ROOT:#x}"
    );
    assert_ne!(KERNEL_ASPACE_ROOT, 0, "and the kernel's space is not the 'nowhere' a parked task holds");
}

/// **X-B — TWO TASKS IN ONE BOX SHARE ONE ADDRESS SPACE, SO THE SECOND IS REFUSED.**
///
/// The sharpest single demonstration that the root is consulted. Both tasks are placed from the SAME
/// box, so they share one page-table tree; the second task's map of an address the first already
/// mapped is refused **even though that task's own map list is empty**. At pristine HEAD both returned
/// `Ok` — each consulted only its private `Vec`, which is why one box could be double-mapped.
/// **X-NC — A NON-CANONICAL VIRTUAL ADDRESS IS REFUSED, AND NOTHING IN THIS CRATE EVER ASKED.**
///
/// `synthyrion_guardmut hunt microkernel` on 2026-09-08: 5 mutable guards, 5 measured, 4 KILLED and **1
/// SURVIVED** — `space.rs:310`, `check_free_range`'s
/// `!is_canonical(virt) || (end != 0 && !is_canonical(end - 1))`. Neutralised, the whole crate's
/// suite stayed green. Every fixture in these eleven test files maps at a small, tidy virtual
/// address — `0x4000`, `0xE000`, `0x1000` — and every one of those is canonical, so the branch this
/// guard exists to take had no reachable input.
///
/// `virt` is `args[0]` of a `MapMemory` syscall: it arrives from ring 3 and is not a value this
/// kernel chose. A non-canonical address is therefore an ORDINARY hostile input, not a corner case —
/// on x86-64 it is any address whose bits 48..63 are not a sign-extension of bit 47, and a real CPU
/// faults on the attempt rather than politely returning an error.
///
/// **Both halves of the condition are driven separately**, because a sweep that only tripped the
/// first would leave the second — the one that catches a range STARTING canonical and ENDING in the
/// non-canonical hole — untested while the guard as a whole read as covered:
///
///   * a `virt` that is itself non-canonical (bit 47 set, bits 48+ clear);
///   * a `virt` that IS canonical and sits one page below the hole, with a `len` that walks the range
///     into it — `end - 1` non-canonical while `virt` is fine.
///
/// And the boundary from the other side, so a `<` that grows into a `<=` is red too: the highest
/// canonical page in the lower half maps successfully.
#[test]
fn x_nc_a_non_canonical_map_request_is_refused_and_writes_nothing() {
    let mut k = kernel();
    let t = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(t, &one.placement().expect("live box")));

    // The lower canonical half is `[0, 2^47)`; `2^47` itself is the first address in the hole.
    const HOLE: u64 = 1 << 47;

    // (what is wrong with it, virt, len)
    let bad: [(&str, u64, u64); 4] = [
        ("virt is the first address in the non-canonical hole", HOLE, PAGE),
        ("virt is deep inside the hole", 0x0001_0000_0000_0000, PAGE),
        ("virt is canonical but the range's END walks into the hole", HOLE - PAGE, 2 * PAGE),
        ("virt is canonical, the range spans the whole hole", HOLE - PAGE, 4 * PAGE),
    ];
    for (why, virt, len) in bad {
        let before = (k.mappings(t).0.map(|m| m.len()), k.address_space_count());
        assert_eq!(
            map(&mut k, t, virt, len),
            SysResult::Invalid,
            "{why}: virt={virt:#x} len={len:#x} must be Invalid — a malformed range is nobody's page"
        );
        assert_eq!(k.translate(t, virt).0, None, "{why}: and installed no translation");
        assert_eq!(
            (k.mappings(t).0.map(|m| m.len()), k.address_space_count()),
            before,
            "{why}: and the refusal wrote nothing"
        );
    }

    // THE POSITIVE CONTROL, and it is the boundary itself: the LAST canonical page below the hole
    // must map. Without this the four assertions above are satisfied by a kernel that refuses every
    // high address, which is a different — and wrong — guard.
    let last_canonical_page = HOLE - PAGE;
    assert_eq!(
        map(&mut k, t, last_canonical_page, PAGE),
        SysResult::Ok(last_canonical_page),
        "the highest canonical page in the lower half is a legal mapping, not a non-canonical one"
    );
    assert!(k.translate(t, last_canonical_page).0.is_some(), "and it really landed");
}

#[test]
fn x_b_two_tasks_in_one_box_share_a_tree_and_the_second_map_is_refused() {
    let mut k = kernel();
    let (a, b) = (confined(&mut k), confined(&mut k));

    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(a, &one.placement().expect("live box")));
    assert!(k.place(b, &one.placement().expect("live box")));
    assert_eq!(k.aspace_root(a), k.aspace_root(b), "same box => same root");

    assert_eq!(map(&mut k, a, 0x4000, PAGE), SysResult::Ok(0x4000), "the first task maps");
    assert_eq!(
        map(&mut k, b, 0x4000, PAGE),
        SysResult::Denied,
        "the SECOND task is refused because the page is present in the SHARED tree"
    );
    assert_eq!(k.mappings(b).0, Some(vec![]), "and its own list — which is empty — did not decide this");
    assert_eq!(k.address_space_count(), 1, "one box materialised exactly one tree");
}

/// **X-C — THE CLOSED NEGATIVE: BOX A CANNOT REACH BOX B'S MEMORY, ENUMERATED NOT SAMPLED.**
///
/// The proof the task demands. Two boxes, one task each, and **every** page either task mapped is
/// translated from **both** tasks' address spaces. The enumeration is closed over the full cross
/// product: `2 owners x N pages x 2 observers`, with the tuple count asserted so the denominator is
/// part of the proof rather than a claim about it.
///
/// The property proven over the whole space:
///
/// > For every page either task mapped, the owner resolves it, and the OTHER box at the SAME virtual
/// > address resolves a **different physical frame** (or nothing). There is **no** (page, observer)
/// > pair where one box reaches a frame belonging to the other, and no frame is issued twice anywhere.
///
/// **Isolation here is physical-frame disjointness, not virtual-address absence** — and the first
/// version of this proof got that wrong, asserting the other box must translate to `None`. It held 0
/// of 16 times, and the assertion was the error, not the code: per-process address spaces exist so the
/// same virtual address IS valid in both and resolves independently. The wrong assertion is recorded
/// here rather than quietly replaced, because "the test was adjusted until it passed" and "the test
/// was wrong for a stated reason" are indistinguishable in a diff.
///
/// Deliberately **tier 4, not tier 5**: `synthyrion_verify::symbolic` is an interval interpreter over scalar
/// `u64`, and this domain is a pair of page-table trees, not an arithmetic one. Forcing it into that
/// shape returns `Unknown` dressed as coverage. Written as a closed enumeration with the tuple count
/// **disclosed in the assertion itself**.
#[test]
fn x_c_closed_negative_no_page_of_one_box_is_reachable_from_the_other() {
    const PAGES: u64 = 8;

    let mut k = kernel();
    let (ta, tb) = (confined(&mut k), confined(&mut k));

    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb) = two_boxes(&mut sb);
    assert!(k.place(ta, &ba.placement().expect("live")));
    assert!(k.place(tb, &bb.placement().expect("live")));
    assert_ne!(k.aspace_root(ta), k.aspace_root(tb), "placed in DIFFERENT spaces");

    // Each task maps the SAME virtual range. Identical addresses is the hard case: if the trees were
    // shared, or the root ignored, these would collide and the test could not tell isolation from luck.
    let a_pages: Vec<u64> = (0..PAGES).map(|i| 0x10_0000 + i * PAGE).collect();
    let b_pages: Vec<u64> = a_pages.clone();
    for &v in &a_pages {
        assert_eq!(map(&mut k, ta, v, PAGE), SysResult::Ok(v), "box A maps {v:#x}");
    }
    for &v in &b_pages {
        assert_eq!(
            map(&mut k, tb, v, PAGE),
            SysResult::Ok(v),
            "box B maps the SAME address {v:#x} — possible only because the tree is different"
        );
    }

    // THE CLOSED ENUMERATION. Every (owner, page, observer) tuple, none sampled.
    //
    // **WHAT ISOLATION ACTUALLY MEANS HERE, and a wrong first assertion recorded rather than edited
    // away.** This proof first asserted that the other box translates the address to `None` — 0 of 16
    // held, and the assertion was WRONG, not the code. Per-process address spaces exist precisely so
    // that the SAME virtual address is valid in both and resolves independently; requiring `None` would
    // have demanded that boxes never share a virtual layout, which is the opposite of the design.
    //
    // The property that is actually the security boundary is **physical-frame disjointness**: box A's
    // `0x10_0000` and box B's `0x10_0000` must land on DIFFERENT frames, so a write through one is
    // unobservable through the other. Measured: `0x1000_0000` vs `0x1000_1000`.
    //
    // **THE STATED REASON WAS CORRECTED ON 2026-08-06 (item 2), the assertion was not.** This comment
    // used to end "every physical frame in the system is bump-allocated once and never reissued, so this
    // is disjointness by construction". That reason is now FALSE — frames are reclaimed and reissued by
    // `synthyrion_pmm` — while the property itself still holds, for a better reason: an allocated frame's bit
    // is SET and `alloc` only returns a frame whose bit is CLEAR, so a frame has at most one holder at a
    // time, and it is only reissued after both paths that free it (`Unmap`, `dispose`) have torn the
    // PTEs down first. The assertion below needed no change **because it never trusted the allocator** —
    // it checks every (owner, page, observer) tuple directly. A proof that had leaned on the stated
    // reason instead would have silently become vacuous the day the allocator started reusing frames;
    // this one just needed its explanation brought back into line with the code.
    let mut checked = 0usize;
    let mut own_resolved = 0usize;
    let mut cross_disjoint = 0usize;
    let mut frames: Vec<u64> = Vec::new();
    for (owner, pages) in [(ta, &a_pages), (tb, &b_pages)] {
        let other = if owner == ta { tb } else { ta };
        for &v in pages.iter() {
            // The owner resolves its own page.
            let own = k.translate(owner, v).0.expect("the owner's page is present in the owner's space");
            own_resolved += 1;
            frames.push(own.0 & !0xFFF);
            checked += 1;

            // The OTHER box, at the SAME virtual address, must never land on the owner's frame —
            // whether it resolves to a different frame or to nothing at all.
            match k.translate(other, v).0 {
                None => cross_disjoint += 1,
                Some(cross) => {
                    assert_ne!(
                        cross.0 & !0xFFF,
                        own.0 & !0xFFF,
                        "CROSS-BOX REACH at {v:#x}: box of task {other} resolved the SAME physical frame \
                         as box of task {owner} — a write through one would be visible through the other"
                    );
                    cross_disjoint += 1;
                }
            }
            checked += 1;
        }
    }

    // THE COUNTS ARE THE CLOSURE. 2 owners x 8 pages x 2 observations = 32 tuples, all constructed.
    assert_eq!(own_resolved, 2 * PAGES as usize, "every owner resolves every one of its own pages");
    assert_eq!(
        cross_disjoint,
        2 * PAGES as usize,
        "and every cross-box observation is frame-disjoint — 16 of 16, not a sample"
    );
    assert_eq!(checked, 32, "closed over 2 owners x 8 pages x 2 observers = 32 tuples");
    assert_eq!(k.address_space_count(), 2, "two boxes => two distinct trees");

    // GLOBAL DISJOINTNESS: no physical frame is issued twice anywhere in the system. Without this the
    // pairwise checks above could all pass while some third mapping aliased one of them.
    let mut sorted = frames.clone();
    sorted.sort_unstable();
    sorted.dedup();
    assert_eq!(
        sorted.len(),
        frames.len(),
        "all {} mapped frames are distinct — no physical page is reachable from two boxes",
        frames.len()
    );
}

/// **X-D — THE LOAD-BEARING TEST: CHANGE ONLY THE ROOT, AND BEHAVIOUR CHANGES.**
///
/// This is the proof that separates "consulted" from "recorded", and it is the one that PASSED at
/// pristine HEAD and now FAILS if the root is ignored. Two kernels, identical in every respect except
/// which box the second task is placed in. Same root => the second map is refused; different root =>
/// it succeeds. If `aspace_root` were still merely recorded, both columns would read `(Ok, Ok)` — which
/// is precisely what was measured beforehand.
#[test]
fn x_d_the_root_is_load_bearing_same_root_and_different_root_disagree() {
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb) = two_boxes(&mut sb);

    // CASE 1 — both tasks in the SAME box.
    let mut k1 = kernel();
    let (a1, b1) = (confined(&mut k1), confined(&mut k1));
    assert!(k1.place(a1, &ba.placement().expect("live")));
    assert!(k1.place(b1, &ba.placement().expect("live")));
    let same = (map(&mut k1, a1, 0x4000, PAGE), map(&mut k1, b1, 0x4000, PAGE));

    // CASE 2 — identical, except the second task is placed in a DIFFERENT box.
    let mut k2 = kernel();
    let (a2, b2) = (confined(&mut k2), confined(&mut k2));
    assert!(k2.place(a2, &ba.placement().expect("live")));
    assert!(k2.place(b2, &bb.placement().expect("live")));
    let diff = (map(&mut k2, a2, 0x4000, PAGE), map(&mut k2, b2, 0x4000, PAGE));

    assert_eq!(same, (SysResult::Ok(0x4000), SysResult::Denied), "one space: the second map is refused");
    assert_eq!(diff, (SysResult::Ok(0x4000), SysResult::Ok(0x4000)), "two spaces: both succeed");
    assert_ne!(
        same, diff,
        "THE LOAD-BEARING ASSERTION: the ONLY difference between these two runs is the aspace_root the \
         second task was placed under. If this ever holds equal, the root has stopped being consulted."
    );
    assert_eq!((k1.address_space_count(), k2.address_space_count()), (1, 2), "one tree vs two");
}

/// **X-E — `Unmap` TEARS DOWN THE REAL PTEs, NOT JUST THE BOOKKEEPING.**
///
/// An `Unmap` that dropped the list entry while leaving the page present would leave the box's memory
/// reachable after the task believed it had let go — the map list saying one thing and the page table
/// another. Both are checked, and the page is confirmed re-mappable afterwards, which it would not be
/// if the PTE had survived.
#[test]
fn x_e_unmap_removes_the_page_from_the_address_space_not_only_from_the_list() {
    let mut k = kernel();
    let id = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(id, &one.placement().expect("live")));

    assert_eq!(map(&mut k, id, 0x2_0000, 2 * PAGE), SysResult::Ok(0x2_0000));
    assert!(k.translate(id, 0x2_0000).0.is_some(), "page 0 present");
    assert!(k.translate(id, 0x2_0000 + PAGE).0.is_some(), "page 1 present — the WHOLE range was mapped");

    assert_eq!(
        k.syscall(id, Request { call: Syscall::Unmap, cap: map_cap(id), args: [0x2_0000, 0, 0, 0] }),
        SysResult::Ok(2 * PAGE),
        "unmap returns the length it removed"
    );
    assert_eq!(k.mappings(id).0, Some(vec![]), "the list is empty");
    assert_eq!(k.translate(id, 0x2_0000).0, None, "AND page 0 is gone from the address space");
    assert_eq!(k.translate(id, 0x2_0000 + PAGE).0, None, "AND so is page 1");
    assert_eq!(
        map(&mut k, id, 0x2_0000, 2 * PAGE),
        SysResult::Ok(0x2_0000),
        "re-mappable — which is impossible if the PTE had survived the unmap"
    );
}

/// **X-F — W^X: NO PAGE THIS KERNEL MAPS IS BOTH WRITABLE AND EXECUTABLE.**
///
/// `MapMemory` installs `WRITABLE | NO_EXECUTE`. The mediation report records that **no NX bit is set
/// anywhere** in the tree and calls it "a weakness, recorded, not a closure"; this closes it for the
/// pages the syscall installs. Checked over every page of a multi-page mapping, not just the first.
#[test]
fn x_f_every_mapped_page_is_writable_and_never_executable() {
    let mut k = kernel();
    let id = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(id, &one.placement().expect("live")));

    const N: u64 = 6;
    assert_eq!(map(&mut k, id, 0x30_0000, N * PAGE), SysResult::Ok(0x30_0000));
    let mut w = 0;
    for i in 0..N {
        let v = 0x30_0000 + i * PAGE;
        assert!(k.is_writable(id, v).0, "page {i} at {v:#x} is writable");
        assert!(!k.is_executable(id, v).0, "and page {i} at {v:#x} is NOT executable — W^X");
        w += 1;
    }
    assert_eq!(w, N, "closed over all {N} pages of the mapping, not the first");
}

/// **X-G — THE REFUSALS PAGING IMPOSES, AND THE ALL-OR-NOTHING PROPERTY.**
///
/// Unaligned, non-canonical, zero-length and wrapping requests are refused **before the tree is
/// touched**, and a refusal installs nothing — the same two-phase shape `kernel::place_subject` uses,
/// because a partial mapping unwound on a rare path leaves that rare path as the only thing between a
/// subject and a half-installed address space.
///
/// The `u64::MAX` case is the tier-5 edge already pinned in this crate: `regions_overlap(0, MAX, MAX, 1)`
/// is **false** because ranges are half-open and exclude `u64::MAX`, so address `u64::MAX` is unmappable
/// by any request. That is safe and deliberate, and it is asserted here rather than left as folklore.
#[test]
fn x_g_malformed_requests_are_refused_and_install_nothing() {
    let mut k = kernel();
    let id = confined(&mut k);
    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(id, &one.placement().expect("live")));

    // (virt, len, why)
    let bad: [(u64, u64, &str); 6] = [
        (0x1800, PAGE, "unaligned virtual address names no page"),
        (0x4000, 0, "zero length"),
        (0x4000, 100, "length is not a whole number of pages"),
        (0x0000_8000_0000_0000, PAGE, "non-canonical: bit 47 not sign-extended"),
        (u64::MAX - PAGE + 1, PAGE, "the end wraps past u64::MAX"),
        (u64::MAX, PAGE, "u64::MAX is unmappable — half-open ranges exclude it"),
    ];
    let mut refused = 0;
    for (v, l, why) in bad {
        let r = map(&mut k, id, v, l);
        assert!(matches!(r, SysResult::Invalid), "{why}: expected Invalid, got {r:?}");
        assert_eq!(k.mappings(id).0, Some(vec![]), "{why}: and NOTHING was installed");
        assert_eq!(k.translate(id, v).0, None, "{why}: and no page is present at the address");
        refused += 1;
    }
    assert_eq!(refused, 6, "closed over all 6 malformed shapes");
}

// ══ ITEM 3 — `VaultOp` REACHES `keyvault` ═════════════════════════════════════════════════════════

/// **X-H — THE THREE REFUSAL STATES ARE DISTINGUISHABLE, AND NONE OF THEM IS `Ok`.**
///
/// The direct answer to the pinned hole. `VaultOp` had ONE outcome — `Ok(n)` — so "no vault",
/// "no authority" and "the vault signed it" were the same answer. They are now three, and the two
/// failures leave the audit counter untouched, which the old counter could not do because every call
/// advanced it unconditionally.
#[test]
fn x_h_no_vault_no_grant_and_granted_are_three_distinct_outcomes() {
    let mut k = kernel();
    let id = unconfined(&mut k);
    let vop =
        |k: &mut Kernel, id: u64| k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [1, 2, 3, 4] });

    // 1. NO VAULT — the operation did not happen, and says so.
    assert!(!k.vault_attached(), "no vault yet");
    assert_eq!(vop(&mut k, id), SysResult::Invalid, "no vault => Invalid, NEVER Ok");
    assert_eq!(k.vault_ops(id), Some(0), "and the counter did not move");
    assert_eq!(k.last_vault_tag(id), None, "and no tag exists");

    // 2. ATTACHED BUT UNGRANTED — the task holds no capability over the key.
    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.aspace.test.secr.1synt.keyvault.aspace.test.secr.1");
    let h = vault.seal(keyvault::selftest_material(5), 0, Vec::new());
    k.attach_vault(vault, h);
    assert!(k.vault_attached());
    assert_eq!(vop(&mut k, id), SysResult::Denied, "attached but ungranted => Denied");
    assert_eq!(k.vault_ops(id), Some(0), "a refusal STILL does not advance the counter");

    // 3. GRANTED — the vault performs a real operation and returns a real tag.
    assert!(k.grant_vault(id, Rights::SIGN));
    assert_eq!(vop(&mut k, id), SysResult::Ok(1), "granted => the vault signs");
    assert_eq!(k.vault_ops(id), Some(1), "and NOW the counter moves");
    let tag = k.last_vault_tag(id).expect("a real HMAC-SHA-512 tag came back from the vault");

    // The tag is the evidence the syscall reached cryptography rather than a counter: it is
    // deterministic in the request, so a different request yields a different tag.
    assert_eq!(vop(&mut k, id), SysResult::Ok(2));
    assert_eq!(k.last_vault_tag(id), Some(tag), "the same request reproduces the same tag");
    let other = k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [9, 9, 9, 9] });
    assert_eq!(other, SysResult::Ok(3));
    assert_ne!(k.last_vault_tag(id), Some(tag), "a DIFFERENT request yields a different tag");
    assert_ne!(k.last_vault_tag(id), Some([0u8; 32]), "and the tag is not a zero placeholder");
}

/// **X-I — A CROWN-JEWEL KEY IS REFUSED, BECAUSE THIS KERNEL CANNOT SATISFY A QUORUM.**
///
/// The vault's M-of-N is post-quantum ML-DSA-87 and binds the op, handle and data. `VaultOp` presents
/// **no approvals**, so a key with `quorum > 0` must be refused — and the counter must not move. A
/// kernel that could satisfy a quorum by itself would defeat the quorum, so this refusal is the
/// correct behaviour and it is proven rather than assumed.
///
/// Both halves are asserted in ONE kernel so the difference is attributable to the quorum alone: an
/// ordinary key succeeds, a crown-jewel key does not.
#[test]
fn x_i_a_quorum_key_is_refused_while_an_ordinary_key_succeeds() {
    let mut k = kernel();
    let id = unconfined(&mut k);

    // The approvers are real ML-DSA-87 public keys, so the quorum is unsatisfiable for the RIGHT
    // reason (no approvals presented) and not because enrolment silently dropped malformed keys.
    let pk1 = keyvault::approver_public_key(&[11u8; 32]);
    let pk2 = keyvault::approver_public_key(&[22u8; 32]);
    assert_eq!(pk1.len(), synthyrion_mldsa::PK_LEN, "a real ML-DSA-87 public key, not a stub");

    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.aspace.test.secr.2synt.keyvault.aspace.test.secr.2");
    let crown = vault.seal(keyvault::selftest_material(1), 2, vec![pk1, pk2]);
    assert_eq!(vault.approver_count(crown), 2, "both approvers enrolled — the quorum IS satisfiable");
    k.attach_vault(vault, crown);
    assert!(k.grant_vault(id, Rights::SIGN), "and the task holds a valid capability");

    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Denied,
        "a crown-jewel key is refused: the capability is valid but no approvals were presented"
    );
    assert_eq!(k.vault_ops(id), Some(0), "and the counter stayed put");
    assert_eq!(k.last_vault_tag(id), None, "and no tag was produced");

    // THE CONTROL. Same kernel, same task, same capability path — only the quorum differs. Without
    // this the proof would pass against a kernel whose VaultOp refused EVERYTHING.
    let mut v2 = keyvault::Vault::with_secret(*b"synt.keyvault.aspace.test.secr.3synt.keyvault.aspace.test.secr.3");
    let ordinary = v2.seal(keyvault::selftest_material(1), 0, Vec::new());
    k.attach_vault(v2, ordinary);
    assert!(k.grant_vault(id, Rights::SIGN));
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Ok(1),
        "the CONTROL: an ordinary key under the identical path succeeds"
    );
}

/// **X-J — REVOCATION REACHES THE SYSCALL, WITHOUT TRACKING A SINGLE OUTSTANDING COPY.**
///
/// The point of `synthyrion_capauth`'s design is that a revoked `SealedCap` is still a value and still
/// carries its MAC — it simply stops verifying. So the grant deliberately stays in this kernel's table
/// after revocation, and the vault refuses it anyway. If this kernel had instead *deleted* the row, the
/// enforcement would be its own bookkeeping and the cryptographic revocation would be untested.
#[test]
fn x_j_revoking_the_vaults_caps_stops_the_syscall_with_the_grant_still_held() {
    let mut k = kernel();
    let id = unconfined(&mut k);
    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.aspace.test.secr.4synt.keyvault.aspace.test.secr.4");
    let h = vault.seal(keyvault::selftest_material(7), 0, Vec::new());
    k.attach_vault(vault, h);
    assert!(k.grant_vault(id, Rights::SIGN));

    let vop =
        |k: &mut Kernel, id: u64| k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] });
    assert_eq!(vop(&mut k, id), SysResult::Ok(1), "works before revocation");

    let gen = k.revoke_vault_caps().expect("a vault is attached");
    assert!(gen > 0, "revocation bumped the generation");

    assert_eq!(vop(&mut k, id), SysResult::Denied, "and the SAME held grant no longer verifies");
    assert_eq!(k.vault_ops(id), Some(1), "the counter did not advance on the refusal");
}

/// **X-K — A PARKED CONFINED TASK STILL CANNOT REACH THE VAULT, NOW THAT THE VAULT IS REAL.**
///
/// The confinement guard and the vault seam are independent, and wiring a real subsystem behind a
/// syscall is exactly when a confinement check gets bypassed by accident. The parked refusal must come
/// from the confinement gate and NOT from the vault being absent, so the vault is attached and the
/// grant issued before the assertion — leaving the parking as the only thing that can refuse.
#[test]
fn x_k_parking_still_refuses_the_vault_even_when_attached_and_granted() {
    let mut k = kernel();
    let id = confined(&mut k);
    assert!(k.awaiting_placement(id), "confined => parked");

    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.aspace.test.secr.5synt.keyvault.aspace.test.secr.5");
    let h = vault.seal(keyvault::selftest_material(2), 0, Vec::new());
    k.attach_vault(vault, h);
    assert!(k.grant_vault(id, Rights::SIGN), "attached AND granted — nothing else can refuse");

    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Denied,
        "a parked task is refused by CONFINEMENT, with a valid vault and a valid grant in place"
    );
    assert_eq!(k.vault_ops(id), Some(0));

    // And placement unlocks it — the control, so the proof is not satisfied by a kernel that refuses
    // every VaultOp.
    let mut sb = Sandboxer::new(DirId(1));
    let one = sb.open_session(&os_rights(), &[Permission::Storage], cap_res());
    assert!(k.place(id, &one.placement().expect("live")));
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [0; 4] }),
        SysResult::Ok(1),
        "the CONTROL: placement unlocks it"
    );
}

// ══ WD-18.2 / VaultOp ABI — THE VERSIONED EVIDENCE ════════════════════════════════════════════════

/// **X-V — A 32-BYTE MAC AND A 4,627-BYTE ML-DSA-87 SIGNATURE COEXIST, AND EACH SAYS WHICH IT IS.**
///
/// `last_vault_tag` was `Option<[u8; 32]>`, and that fixed width silently decided the ABI: a
/// post-quantum signature could not be recorded, so the only operation the kernel could witness was
/// the classical MAC. Widening the field would put 4.5 KB in every task control block; truncating the
/// signature to 32 bytes would fit the old shape, compile, and be evidence of nothing — a truncated
/// ML-DSA-87 signature verifies as nothing at all.
///
/// So the evidence carries its own version, and the primitive is chosen by the KEY's kind rather than
/// by a syscall argument — `args` is caller payload (X-H above passes `[1,2,3,4]`), so a mode selector
/// there would have collided with bytes callers already use.
#[test]
fn x_v_vault_evidence_is_versioned_so_both_widths_coexist() {
    use microkernel::VaultEvidence;

    // ── a MAC key: v1 evidence, 32 bytes ──────────────────────────────────────────────────────────
    let mut k = kernel();
    let id = unconfined(&mut k);
    let mut vault = keyvault::Vault::with_secret(*b"synt.keyvault.evidence.test.sec1synt.keyvault.evidence.test.sec1");
    let h = vault.seal(keyvault::selftest_material(7), 0, Vec::new());
    assert_eq!(vault.evidence_kind(h), Some(keyvault::EvidenceKind::Mac32), "a sealed secret drives a MAC");
    k.attach_vault(vault, h);
    assert!(k.grant_vault(id, Rights::SIGN));
    assert_eq!(
        k.syscall(id, Request { call: Syscall::VaultOp, cap: vault_cap(id), args: [1, 2, 3, 4] }),
        SysResult::Ok(1)
    );
    let ev = k.last_vault_evidence(id).expect("evidence exists").clone();
    assert_eq!(ev.version(), 1, "a MAC declares v1");
    assert_eq!(ev.bytes().len(), 32, "and is 32 bytes");
    assert!(!ev.is_post_quantum(), "HMAC is not post-quantum authenticity");
    assert_eq!(k.last_vault_tag(id).as_ref().map(|t| &t[..]), Some(ev.bytes()), "the v1 view still works");

    // ── a signing seed: v2 evidence, a full ML-DSA-87 signature ───────────────────────────────────
    let mut k2 = kernel();
    let id2 = unconfined(&mut k2);
    let mut vault2 = keyvault::Vault::with_secret(*b"synt.keyvault.evidence.test.pq.1synt.keyvault.evidence.test.pq.1");
    let h2 = vault2.seal_signing([9u8; 32], 0, Vec::new());
    assert_eq!(vault2.evidence_kind(h2), Some(keyvault::EvidenceKind::MlDsa87), "a seed drives ML-DSA-87");
    k2.attach_vault(vault2, h2);
    assert!(k2.grant_vault(id2, Rights::SIGN));
    assert_eq!(
        k2.syscall(id2, Request { call: Syscall::VaultOp, cap: vault_cap(id2), args: [1, 2, 3, 4] }),
        SysResult::Ok(1),
        "the SAME syscall, unchanged, now reaches post-quantum signing"
    );
    let pq = k2.last_vault_evidence(id2).expect("pq evidence exists").clone();
    assert_eq!(pq.version(), 2, "an ML-DSA-87 signature declares v2");
    assert!(pq.is_post_quantum(), "and IS post-quantum authenticity");
    assert_eq!(pq.bytes().len(), 4627, "FIPS 204 ML-DSA-87 detached signature width");
    assert!(matches!(pq, VaultEvidence::MlDsa87(_)));

    // **THE TRUNCATION THAT WOULD HAVE COMPILED.** `last_vault_tag` must NOT hand back the first 32
    // bytes of a signature: it would look like a tag, compare like a tag, and verify as nothing.
    assert_eq!(
        k2.last_vault_tag(id2),
        None,
        "a PQ signature must NOT be narrowed to 32 bytes by the v1 accessor — that is the truncation"
    );

    // The two widths are genuinely different, so nothing here is satisfied by both being the same.
    assert_ne!(ev.version(), pq.version());
    assert_ne!(ev.bytes().len(), pq.bytes().len());
    assert_ne!(&pq.bytes()[..32], ev.bytes(), "and the signature's head is not the MAC");

    // A refused PQ op leaves the evidence and the counter alone — asserted on the KERNEL, which holds
    // the state, not on the SysResult that reported the refusal.
    let before = k2.last_vault_evidence(id2);
    let other = unconfined(&mut k2); // a task that was never granted authority over the key
    assert_eq!(
        k2.syscall(other, Request { call: Syscall::VaultOp, cap: vault_cap(other), args: [1, 2, 3, 4] }),
        SysResult::Denied,
        "an ungranted task is refused"
    );
    assert_eq!(k2.last_vault_evidence(other), None, "and forged no evidence of its own");
    assert_eq!(k2.vault_ops(other), Some(0), "and moved no counter");
    assert_eq!(k2.last_vault_evidence(id2), before, "and did not disturb the granted task's evidence");
}
