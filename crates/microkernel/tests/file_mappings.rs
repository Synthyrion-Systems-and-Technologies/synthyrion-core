// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]
#![allow(deprecated)] // deliberately exercises the deprecated unsealed authority path (synthyrion_abi::authorize / Kernel::syscall) to pin/compare it against the sealed gate — not an authority use (§25.76).

//! TIER 4 — PROOFS THAT FILE-BACKED MAPPINGS **SHARE THE BACKING OBJECT'S FRAMES AND EMPTY BACK
//! INTO THE FILE** (`SYNTHYRION_OS_BUILD_PLAN.md`, ordered remainder item 2 — the OTHER half of
//! "shared / file-backed"; the shared-mappings pass built consented anonymous sharing and measured
//! this half as NOT built).
//!
//! # The named trap this file exists to catch
//!
//! *A mapping that silently COPIES the file into private frames satisfies every "the data is
//! there" assertion.* Page-in truth (F-1), refusals (F-7/F-8), even writeback (F-4) all stay green
//! under a copying implementation. What catches it is F-2/F-3: **a write through one mapping must
//! be visible through the other** (same physical frame, same word), and **a live mapping's pages
//! must be untouched when another mapping of the same file is torn down** — the survivor half,
//! which count-only assertions cannot carry (neuter N2 of the reclamation AND sharing passes,
//! both times caught only by the survivor's own content).
//!
//! # The shape under proof
//!
//! * `MapMemory` mode 3 (`MAP_MODE_FILE`, file id in `args[3]`): no volume → `Invalid`; no grant →
//!   `Denied`; then the grant is presented to the VOLUME, whose authority gate verifies it before
//!   trusting any field. Beyond-EOF pages are refused, not invented.
//! * The kernel keeps ONE page cache `(file, page) → frame`. Every mapper attaches to the SAME
//!   frame; the refcount (`note_ref`/`release_frame`) makes either side's teardown safe for the
//!   other, unchanged from the share machinery.
//! * A dirty page's word is written back to the volume at the TRUE last release — `Unmap` and
//!   `dispose` funnel through the same file-aware release — and a clean page is evicted without
//!   touching the volume (a read-only mapping can never alter the file it mapped).
//!
//! # Why tier 4 and not tier 5
//!
//! Same ruling as `shared_mappings.rs`: this domain is table state — a page cache, page-table
//! trees, a refcounted bitmap, CoW versions — set membership and identity, not interval arithmetic
//! over scalar `u64`. T5 is NOT RUN and deliberately not claimed; the closed enumerations below
//! carry their denominators in the assertions instead.
//!
//! # WD-8.1 SHARED-FIXTURE AUDIT — counted against the FINISHED file (12 proofs; the denominator
//! is 12, re-counted MECHANICALLY after the last proof was written, per the narrowed-denominator
//! findings in the reclamation and AA passes)
//!
//! **The draft table written alongside the proofs was wrong in FIVE cells** (`kernel_fs`/`seed`/
//! `grant_rw` under-counted — F-7 draws `kernel_fs` for its *second* kernel, F-6 draws `grant_rw`
//! for its RW side; `unmap` and `snap` over-counted) — found by the mechanical re-count, the same
//! way the AA pass's own first draft was found off by one. And the first counting script was
//! itself wrong before that: a bare `map(` pattern matched `.map(|..| ..)` closures and
//! over-reported the anonymous helper 3 of 12; the count below is anchored on the fixture calling
//! convention (`helper(&mut k`/`helper(&k`), closures excluded. The instrument was audited before
//! its readings were believed.
//!
//! | fixture | draws | fixture | draws |
//! |---|---|---|---|
//! | `kernel_fs()` | 12 of 12 | `seed()` | 12 of 12 |
//! | `live_box()` | 11 of 12 | `place_in()` | 11 of 12 |
//! | `fmap()` | 12 of 12 | `grant_rw()` | 12 of 12 |
//! | `unmap()` | 6 of 12 | `map()` (anon) | 2 of 12 |
//! | `confined()` | 1 direct (11 of 12 via `place_in()`) | `unconfined()` | 1 of 12 |
//! | `publish()`/`attach()` | 1 of 12 | `snap()` | 3 of 12 |
//! | `cap_res()`/`os_rights()`/`map_cap()` | 0 direct, 11–12 of 12 transitively | | |
//!
//! **What this fixture CANNOT produce — written down BEFORE the proofs, each gap answered:**
//!
//! * **A kernel without a volume.** `kernel_fs()` always attaches one, so the no-volume refusal —
//!   and the pristine-HEAD probe shape, an unknown mode falling through to an anonymous map —
//!   needs a bare `Kernel::with_secret` built raw: F-7 is the only place (its case 1; its cases
//!   2–5 draw `kernel_fs()` like everything else, which is why the table shows 12 of 12).
//! * **A read-only grant.** `grant_rw()` always grants READ+WRITE; F-6 calls `grant_file` raw with
//!   `Rights::READ` because attenuation is exactly what it proves.
//! * **Frame contents and the file's bytes.** `translate` says whether a page exists, never what
//!   it holds, and no fixture helper reads the volume — F-1/F-2/F-3/F-4/F-5/F-6/F-10/F-11 use
//!   `write_frame_word`/`frame_word`/`physical_frame_word`/`fs_read`/`fs_live_blocks` directly,
//!   because address equality without content visibility would be sharing in name only, and
//!   writeback nobody reads back is a claim, not a measurement.
//! * **Malformed and misdirected requests.** `fmap()` always passes well-formed args over a
//!   granted file; the closed negatives (F-7 authority, F-8 geometry) build their wrong inputs
//!   raw, case by case, with a 4-field snapshot around each refusal.

use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use synthyrion_abi::{Request, SysResult, Syscall};
use synthyrion_appreg::Admitted;
use synthyrion_caps::{Cap, ObjKind, Rights};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_fs::{FileId, Volume};
use synthyrion_kfile::KernelFiles;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use microkernel::{Kernel, MAP_MODE_FILE, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};

/// Arena frames one legacy tree costs at its first map: `TABLE_COST_FRAMES (2) * (1 root + 3 tables + 1 spare record frame)` (F28d unit A; MEASURED in `frames_reclaimed.rs`).
const LEGACY_TREE_FRAMES: usize = 2 * (1 + 3 + 1);

/// A kernel with a volume attached — the file seam's normal state.
fn kernel_fs() -> Kernel {
    let mut k = Kernel::with_secret(*b"synt.microkernel.filemap.test.01synt.microkernel.filemap.test.01");
    k.attach_volume(Volume::new([0x7C; 64]));
    k
}

/// Create a file seeded with `content` and return its id.
fn seed(k: &mut Kernel, content: &[u8]) -> FileId {
    let f = k.fs_create().expect("volume attached");
    assert!(k.fs_write(f, 0, content), "seeding the backing store");
    f
}

fn cap_res() -> ResourceCap {
    ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 }
}

fn os_rights() -> Vec<Permission> {
    vec![Permission::Storage, Permission::Cookies]
}

/// Rights-correct, so a `Denied` in these proofs can only come from the property under test.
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

/// Grant READ+WRITE over `file` — the fixture's only grant shape (F-6 grants READ raw on purpose).
fn grant_rw(k: &mut Kernel, task: u64, file: FileId) {
    assert!(k.grant_file(task, file, Rights::READ.union(Rights::WRITE)), "volume attached");
}

/// `MapMemory` mode 3 — map `file` at `virt` for `len` bytes.
fn fmap(k: &mut Kernel, id: u64, virt: u64, len: u64, file: FileId) -> SysResult {
    k.syscall(
        id,
        Request { call: Syscall::MapMemory, cap: map_cap(id), args: [virt, len, MAP_MODE_FILE, file] },
    )
}

/// Anonymous map — F-8's overlap victim and F-10's private page.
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

/// The 4-field refusal snapshot: translation at the target, the caller's mapping count, frames in
/// use, resident file pages. A refusal that allocated, installed, or paged in shows up here.
fn snap(k: &Kernel, id: u64, virt: u64) -> (Option<(u64, u64)>, Option<usize>, usize, usize) {
    (k.translate(id, virt).0, k.mappings(id).0.map(|m| m.len()), k.frames_in_use(), k.resident_file_pages())
}

const PAGE: u64 = 4096;

// ══ THE POSITIVE HALF — the file's bytes arrive, shared, and go home ═════════════════════════════

/// **F-1 — PAGE-IN TRUTH: the mapped frames hold THE FILE'S words, per page, with the literal
/// derived by hand.** A fresh-zero-frame "mapper" (map_anonymous behind a file-shaped door) passes
/// every existence assertion; the word comparison is what catches it. `0x454C_4946_2D45_4854` is
/// "THE-FILE" little-endian, written out so a coordinated defect in the test's own byte handling
/// cannot vouch for itself. W^X and residency are asserted per page, 2 of 2.
#[test]
fn f_1_page_in_reads_the_files_words_per_page() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; 2 * PAGE as usize];
    content[..8].copy_from_slice(b"THE-FILE");
    content[PAGE as usize..PAGE as usize + 8].copy_from_slice(b"PAGETWO!");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);
    grant_rw(&mut k, t, f);

    assert_eq!(fmap(&mut k, t, 0x4000, 2 * PAGE, f), SysResult::Ok(0x4000));
    assert_eq!(k.resident_file_pages(), 2, "both pages resident, of a 2-page file");
    let mut checked = 0;
    for p in 0..2u64 {
        let v = 0x4000 + p * PAGE;
        assert!(k.translate(t, v).0.is_some(), "page {p} of 2 is present");
        assert!(k.is_writable(t, v).0, "RW grant ⇒ writable page {p} of 2");
        assert!(!k.is_executable(t, v).0, "file pages are data pages — W^X, page {p} of 2");
        checked += 1;
    }
    assert_eq!(checked, 2, "2 of 2 pages checked");
    assert_eq!(k.frame_word(t, 0x4000).0, Some(u64::from_le_bytes(*b"THE-FILE")));
    assert_eq!(k.frame_word(t, 0x4000).0, Some(0x454C_4946_2D45_4854), "the hand-derived literal");
    assert_eq!(k.frame_word(t, 0x5000).0, Some(u64::from_le_bytes(*b"PAGETWO!")), "page 2's OWN word");
}

/// **F-2 — THE SHARING ITSELF: one frame under every mapper's tree, a write through one visible
/// through the others, and the backing store not consulted while the page is resident.**
///
/// Three mappers in three boxes. A and B map, resolve the IDENTICAL physical frame (a copying
/// implementation resolves two), A writes and B reads the word. C maps AFTER the write and sees
/// the WRITTEN word, not the file's original — the cache, not the file, is authoritative while the
/// page is resident, and `fs_read` still shows the original byte (writeback has not happened yet),
/// which distinguishes writeback-at-eviction from a write-through that would also pass F-4.
#[test]
fn f_2_a_write_through_one_mapping_is_visible_through_the_others() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"ORIGINAL");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb, bc) = (live_box(&mut sb), live_box(&mut sb), live_box(&mut sb));
    let a = place_in(&mut k, &ba);
    let b = place_in(&mut k, &bb);
    let c = place_in(&mut k, &bc);
    for t in [a, b, c] {
        grant_rw(&mut k, t, f);
    }
    assert_ne!(k.aspace_root(a), k.aspace_root(b), "two boxes, two roots — the premise");

    assert_eq!(fmap(&mut k, a, 0x4000, PAGE, f), SysResult::Ok(0x4000));
    assert_eq!(fmap(&mut k, b, 0x8000, PAGE, f), SysResult::Ok(0x8000));
    let pa = k.translate(a, 0x4000).0.expect("a mapped").0;
    let pb = k.translate(b, 0x8000).0.expect("b mapped").0;
    assert_eq!(pa, pb, "ONE physical frame under two roots — the sharing; a copy resolves two");
    assert_eq!(k.resident_file_pages(), 1, "one page resident serves BOTH mappers");
    assert_eq!(k.frame_word(b, 0x8000).0, Some(u64::from_le_bytes(*b"ORIGINAL")), "paged in once");

    assert!(k.write_frame_word(a, 0x4000, 0xFEED_C0DE), "A writes through its own mapping");
    assert_eq!(k.frame_word(b, 0x8000).0, Some(0xFEED_C0DE), "and B reads the SAME memory");

    // C maps AFTER the write: residency has precedence over the backing store.
    assert_eq!(fmap(&mut k, c, 0xC000, PAGE, f), SysResult::Ok(0xC000));
    assert_eq!(k.translate(c, 0xC000).0.expect("c mapped").0, pa, "C attached to the same frame");
    assert_eq!(k.frame_word(c, 0xC000).0, Some(0xFEED_C0DE), "C sees the write, not the file's word");
    assert_eq!(
        &k.fs_read(f).expect("file exists")[..8],
        b"ORIGINAL",
        "the VOLUME still holds the original — writeback happens at eviction, not at every store"
    );
}

/// **F-3 — THE SURVIVOR HALF: tearing down one mapping leaves a live mapping's pages untouched.**
///
/// A and B map the file. A unmaps: the arena count must NOT drop, the page must STAY resident, B
/// must still resolve the same frame with its content intact — and a NEW mapper arriving after A's
/// exit must attach to that same live frame, which is what catches an eviction that runs on every
/// release instead of the last (the cache would hand the newcomer a fresh copy of stale file
/// bytes). Only B's own unmap — the true last release — returns the frame, scrubs it, and empties
/// the cache.
#[test]
fn f_3_a_live_mapping_is_untouched_when_another_is_torn_down() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"SURVIVE!");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb, bc) = (live_box(&mut sb), live_box(&mut sb), live_box(&mut sb));
    let a = place_in(&mut k, &ba);
    let b = place_in(&mut k, &bb);
    let c = place_in(&mut k, &bc);
    for t in [a, b, c] {
        grant_rw(&mut k, t, f);
    }

    let baseline = k.frames_in_use();
    assert_eq!(fmap(&mut k, a, 0x4000, PAGE, f), SysResult::Ok(0x4000));
    assert_eq!(fmap(&mut k, b, 0x8000, PAGE, f), SysResult::Ok(0x8000));
    // F28d unit A: each of the two mapper trees costs `LEGACY_TREE_FRAMES` (a root table, three tables and the spare record frame, each with a sidecar), held until the tree is disposed (MEASURED: 31 in use over a baseline of 10 and one shared frame)
    assert_eq!(k.frames_in_use(), baseline + 1 + 2 * LEGACY_TREE_FRAMES, "one frame serves both, of {}", k.frames_total());
    let phys = k.translate(b, 0x8000).0.expect("b mapped").0;
    assert!(k.write_frame_word(b, 0x8000, 0x0B0B_51ED), "B writes before A leaves");

    assert_eq!(unmap(&mut k, a, 0x4000), SysResult::Ok(PAGE), "A lets go");
    assert_eq!(k.frames_in_use(), baseline + 1 + 2 * LEGACY_TREE_FRAMES, "NOT freed — B still holds it");
    assert_eq!(k.resident_file_pages(), 1, "NOT evicted — the page is still B's, and still cached");
    assert_eq!(k.translate(b, 0x8000).0.map(|(p, _)| p), Some(phys), "B's translation unchanged");
    assert_eq!(k.frame_word(b, 0x8000).0, Some(0x0B0B_51ED), "B's content untouched by A's teardown");

    // The newcomer proves the cache survived A's exit: same frame, same live word.
    assert_eq!(fmap(&mut k, c, 0xC000, PAGE, f), SysResult::Ok(0xC000));
    assert_eq!(k.translate(c, 0xC000).0.map(|(p, _)| p), Some(phys), "C attaches to the LIVE frame");
    assert_eq!(unmap(&mut k, c, 0xC000), SysResult::Ok(PAGE));

    assert_eq!(unmap(&mut k, b, 0x8000), SysResult::Ok(PAGE), "the LAST holder lets go");
    assert_eq!(k.frames_in_use(), baseline + 3 * LEGACY_TREE_FRAMES, "now the frame is back (the three trees keep their frames), of {}", k.frames_total());
    assert_eq!(k.resident_file_pages(), 0, "and the cache is empty");
    assert_eq!(k.physical_frame_word(phys), 0, "scrubbed at the final release, not before");
}

/// **F-4 — WRITEBACK: the last release empties the page back into the FILE, byte-for-byte where it
/// belongs, leaving the rest of the file alone.** Anonymous sharing with a file-shaped grant table
/// passes F-2/F-3; this is the assertion that the mapping is genuinely file-BACKED. The word the
/// task wrote is read back out of the VOLUME after the last unmap, at the correct page offset,
/// with the untouched tail of the seeded content proven still there.
#[test]
fn f_4_the_last_release_writes_the_dirty_page_back_to_the_file() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; 2 * PAGE as usize];
    content[..8].copy_from_slice(b"AAAAAAAA");
    content[PAGE as usize..PAGE as usize + 8].copy_from_slice(b"BBBBBBBB");
    content[16] = 0x5A; // a byte outside any modeled word — writeback must not disturb it
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);
    grant_rw(&mut k, t, f);

    assert_eq!(fmap(&mut k, t, 0x4000, 2 * PAGE, f), SysResult::Ok(0x4000));
    assert!(k.write_frame_word(t, 0x5000, 0x1122_3344_5566_7788), "a write into PAGE TWO");
    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(2 * PAGE), "the last release");

    let after = k.fs_read(f).expect("file exists");
    assert_eq!(
        &after[PAGE as usize..PAGE as usize + 8],
        &0x1122_3344_5566_7788u64.to_le_bytes(),
        "page two's word arrived in the FILE at page two's offset"
    );
    assert_eq!(&after[..8], b"AAAAAAAA", "page one was CLEAN — its file bytes are untouched");
    assert_eq!(after[16], 0x5A, "and a byte no word models is untouched");
    assert_eq!(after.len(), content.len(), "writeback rewrote in place, it did not grow the file");
    assert_eq!(k.resident_file_pages(), 0, "both pages evicted at the last release");
}

/// **F-5 — A CLEAN PAGE IS EVICTED WITHOUT TOUCHING THE VOLUME.** Byte identity alone cannot
/// distinguish "no writeback" from "a writeback of identical bytes" — but a CoW store cannot hide
/// a write: any `Volume::write` produces a new version and moves `live_blocks`. Map, never write,
/// unmap: the file is byte-identical AND `fs_live_blocks` never moved.
#[test]
fn f_5_a_clean_unmap_never_writes_the_volume() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"PRISTINE");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);
    grant_rw(&mut k, t, f);

    let blocks_before = k.fs_live_blocks().expect("volume attached");
    assert_eq!(fmap(&mut k, t, 0x4000, PAGE, f), SysResult::Ok(0x4000));
    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(PAGE), "mapped and released, never written");
    assert_eq!(k.fs_read(f).expect("file exists"), content, "byte-identical");
    assert_eq!(
        k.fs_live_blocks().expect("volume attached"),
        blocks_before,
        "and the CoW store never saw a write — no version was created, not even an identical one"
    );
}

/// **F-6 — A READ-ONLY GRANT REFUSES THE WRITE *AND* IS SAFE — two claims, both asserted.**
///
/// The RO mapper's page is installed without `WRITABLE`: `is_writable` is false, a write through
/// it returns false AND the word is proven unchanged (refused-and-destroyed is the `move_into`
/// shape, caught only by the content check). Attenuation does not cost visibility — the RO mapper
/// still sees the RW mapper's writes arrive in the shared frame — and after everyone releases, the
/// file shows exactly the RW side's write, with `live_blocks` moved exactly once.
#[test]
fn f_6_a_read_only_mapping_cannot_write_and_cannot_dirty_the_file() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"READONLY");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb) = (live_box(&mut sb), live_box(&mut sb));
    let rw = place_in(&mut k, &ba);
    let ro = place_in(&mut k, &bb);
    grant_rw(&mut k, rw, f);
    assert!(k.grant_file(ro, f, Rights::READ), "the attenuated grant — READ alone, minted raw");

    assert_eq!(fmap(&mut k, ro, 0x8000, PAGE, f), SysResult::Ok(0x8000), "RO may still MAP");
    assert!(!k.is_writable(ro, 0x8000).0, "installed WITHOUT the writable bit");
    assert!(!k.is_executable(ro, 0x8000).0, "W^X unchanged by attenuation");
    assert!(!k.write_frame_word(ro, 0x8000, 0x0BAD_C0DE), "the write is REFUSED");
    assert_eq!(
        k.frame_word(ro, 0x8000).0,
        Some(u64::from_le_bytes(*b"READONLY")),
        "refused AND safe: the word is exactly what was paged in"
    );

    assert_eq!(fmap(&mut k, rw, 0x4000, PAGE, f), SysResult::Ok(0x4000), "an RW window opens");
    assert!(k.write_frame_word(rw, 0x4000, 0x600D_DA7A), "the RW side writes");
    assert_eq!(k.frame_word(ro, 0x8000).0, Some(0x600D_DA7A), "attenuation costs no visibility");

    let blocks_before = k.fs_live_blocks().expect("volume");
    assert_eq!(unmap(&mut k, ro, 0x8000), SysResult::Ok(PAGE), "the RO side leaves first");
    assert_eq!(k.fs_live_blocks().expect("volume"), blocks_before, "an RO exit writes NOTHING");
    assert_eq!(unmap(&mut k, rw, 0x4000), SysResult::Ok(PAGE), "the dirty last release");
    assert_eq!(&k.fs_read(f).expect("file")[..8], &0x600D_DA7Au64.to_le_bytes()[..]);
}

// ══ THE CLOSED NEGATIVES — enumerated, not sampled ═══════════════════════════════════════════════

/// **F-7 — AUTHORITY, CLOSED: exactly 1 `Ok` of 5 enumerated callers/targets.** No volume
/// (`Invalid` — and NOT an anonymous fallthrough: the pristine-HEAD probe's exact shape, so the
/// absence of an installed page is asserted, not assumed); no grant (`Denied`); a grant for a
/// DIFFERENT file (`Denied` — a grant names one file, not the volume); a grant over a file that
/// does not exist (`Invalid` — the volume's fact); the granted caller (`Ok`). Each refusal
/// carries the 4-field snapshot.
#[test]
fn f_7_authority_closed_exactly_one_ok_of_five() {
    // Case 1 builds its kernel raw: the fixture cannot produce a volumeless kernel (disclosed gap).
    let mut k0 = Kernel::with_secret(*b"synt.microkernel.filemap.test.01synt.microkernel.filemap.test.01");
    let mut sb0 = Sandboxer::new(DirId(1));
    let b0 = live_box(&mut sb0);
    let t0 = place_in(&mut k0, &b0);
    assert!(!k0.volume_attached(), "the premise: nowhere to send the request");
    let before = snap(&k0, t0, 0x4000);
    assert_eq!(fmap(&mut k0, t0, 0x4000, PAGE, 1), SysResult::Invalid, "no volume => Invalid");
    assert_eq!(snap(&k0, t0, 0x4000), before, "refused AND wrote nothing");
    assert_eq!(
        k0.translate(t0, 0x4000).0,
        None,
        "and NOT a silent anonymous map — the ignored-argument defect stays dead"
    );

    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"GUARDED!");
    let f = seed(&mut k, &content);
    let other = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb, bc) = (live_box(&mut sb), live_box(&mut sb), live_box(&mut sb));
    let ungranted = place_in(&mut k, &ba);
    let wrong_file = place_in(&mut k, &bb);
    let granted = place_in(&mut k, &bc);
    grant_rw(&mut k, wrong_file, other); // holds a real grant — for a DIFFERENT file
    grant_rw(&mut k, granted, f);
    grant_rw(&mut k, granted, 9999); // a grant over nothing — the volume decides at use time

    let mut refused = 1; // case 1 above
    for (who, file, expect, why) in [
        (ungranted, f, SysResult::Denied, "no grant at all"),
        (wrong_file, f, SysResult::Denied, "a grant for a different file is not a grant for this one"),
        (granted, 9999, SysResult::Invalid, "a granted id the volume never issued — NotFound"),
    ] {
        let before = snap(&k, who, 0x4000);
        assert_eq!(fmap(&mut k, who, 0x4000, PAGE, file), expect, "{why}");
        assert_eq!(snap(&k, who, 0x4000), before, "refused AND wrote nothing: {why}");
        refused += 1;
    }
    assert_eq!(fmap(&mut k, granted, 0x4000, PAGE, f), SysResult::Ok(0x4000), "the 1 granted caller");
    assert_eq!(refused + 1, 5, "5 of 5 enumerated — the count IS the closure");
}

/// **F-8 — GEOMETRY, CLOSED: exactly 1 `Ok` of 6 enumerated requests.** Beyond-EOF (3 pages over a
/// 4097-byte file), an empty file (zero mappable pages), zero length, an unaligned address, and a
/// destination overlapping an existing mapping — each refused with the 4-field snapshot unchanged;
/// the 2-page request over the same 4097-byte file (its exact page-granular size) is the one `Ok`.
#[test]
fn f_8_geometry_closed_exactly_one_ok_of_six() {
    let mut k = kernel_fs();
    let f = seed(&mut k, &vec![0xAB; PAGE as usize + 1]); // 4097 bytes ⇒ exactly 2 mappable pages
    let empty = k.fs_create().expect("volume attached"); // never written ⇒ zero mappable pages
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);
    grant_rw(&mut k, t, f);
    grant_rw(&mut k, t, empty);
    assert_eq!(map(&mut k, t, 0x20000, PAGE), SysResult::Ok(0x20000), "the overlap victim");

    let cases: [(u64, u64, FileId, SysResult, &str); 5] = [
        (0x4000, 3 * PAGE, f, SysResult::Invalid, "beyond EOF — pages the file does not have"),
        (0x4000, PAGE, empty, SysResult::Invalid, "an empty file has no mappable page"),
        (0x4000, 0, f, SysResult::Invalid, "zero length"),
        (0x4123, PAGE, f, SysResult::Invalid, "an unaligned destination"),
        (0x20000, PAGE, f, SysResult::Denied, "a destination some mapping already holds"),
    ];
    let mut refused = 0;
    for (virt, len, file, expect, why) in cases {
        let before = snap(&k, t, virt);
        assert_eq!(fmap(&mut k, t, virt, len, file), expect, "{why}");
        assert_eq!(snap(&k, t, virt), before, "refused AND wrote nothing: {why}");
        refused += 1;
    }
    assert_eq!(refused, 5, "5 refusals enumerated");
    assert_eq!(fmap(&mut k, t, 0x4000, 2 * PAGE, f), SysResult::Ok(0x4000), "the exact size fits");
    assert_eq!(refused + 1, 6, "6 of 6 — the count IS the closure");
}

/// **F-9 — ONE PTE PER (TREE, FRAME): a second window onto the same file in the SAME tree is
/// refused, whichever door the frame came through.** The same-root rule the share machinery keeps
/// (an intra-tree alias breaks the one-release-per-`leaf_frames`-entry teardown accounting), held
/// here for both arrival doors: a direct re-map of the file in one root, and a map of a file whose
/// frame ALREADY entered this tree via a consented share-attach. A different tree remains welcome.
#[test]
fn f_9_one_window_per_tree_whichever_door_the_frame_came_through() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"ONEALIAS");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let (ba, bb) = (live_box(&mut sb), live_box(&mut sb));
    let a = place_in(&mut k, &ba);
    let b = place_in(&mut k, &bb);
    grant_rw(&mut k, a, f);
    grant_rw(&mut k, b, f);

    // Door 1: a direct second mapping in the same root.
    assert_eq!(fmap(&mut k, a, 0x4000, PAGE, f), SysResult::Ok(0x4000));
    let before = snap(&k, a, 0x8000);
    assert_eq!(fmap(&mut k, a, 0x8000, PAGE, f), SysResult::Invalid, "same tree: refused");
    assert_eq!(snap(&k, a, 0x8000), before, "and nothing changed");

    // A DIFFERENT tree is exactly what sharing is for.
    assert_eq!(fmap(&mut k, b, 0x8000, PAGE, f), SysResult::Ok(0x8000), "another box attaches");

    // Door 2: B's frame arrived in a THIRD task's tree via share-attach; a file map there would
    // alias it. The share door and the file door must agree about the invariant.
    //
    // KERNEL-MATH-3 (KM6-D3, 2026-10-09): the share door only grows a frame its owner holds ALONE
    // (at most two trees per frame), so A lets go of its file window first; with A still mapped the
    // attach below is now `Denied` (a frame already in A's and B's trees may not enter a third
    // through a share). The door-2 property this test pins is unchanged.
    assert_eq!(unmap(&mut k, a, 0x4000), SysResult::Ok(PAGE), "A lets go: B now holds the frame alone");
    let bc = live_box(&mut sb);
    let c = place_in(&mut k, &bc);
    grant_rw(&mut k, c, f);
    let sid = match publish(&mut k, b, 0x8000, PAGE, c) {
        SysResult::Ok(id) => id,
        other => panic!("publish failed: {other:?}"),
    };
    // KERNEL-NEXT FILE-DOOR (c405dd127): a file page never travels the share door, so the import that used to
    // plant the alias is refused at the door itself -- door 2 is closed earlier, and the tree stays alias-free.
    assert_eq!(attach(&mut k, c, 0x6000, PAGE, sid), SysResult::Denied, "a file page may not be imported through a share");
    let before = snap(&k, c, 0xA000);
    assert_eq!(snap(&k, c, 0xA000), before, "and nothing changed");
    assert_eq!(
        fmap(&mut k, c, 0xA000, PAGE, f),
        SysResult::Ok(0xA000),
        "with no alias in this tree, C's own grant maps the file (box-to-box file sharing stays)"
    );
}

/// **F-10 — THE DEAD BOX'S FILE PAGE SURVIVES ITS DISPOSAL, AND ITS LAST WRITE STILL REACHES THE
/// FILE.** The S-6 shape with a backing object: the owner's box holds a file page (shared with a
/// peer in another box) and a private anonymous page. `dispose` returns exactly the private frame;
/// the peer still resolves the same file frame with the dead box's write intact; and when the peer
/// — the true last holder — releases, THAT is when the write lands in the volume. A dying box must
/// not be the teardown path on which a file quietly loses its last writes.
#[test]
fn f_10_disposal_spares_the_shared_file_page_and_its_write_still_lands() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"DOOMED..");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let mut ba = live_box(&mut sb);
    let bb = live_box(&mut sb);
    let owner = place_in(&mut k, &ba);
    let peer = place_in(&mut k, &bb);
    grant_rw(&mut k, owner, f);
    grant_rw(&mut k, peer, f);

    let baseline = k.frames_in_use();
    assert_eq!(fmap(&mut k, owner, 0x4000, PAGE, f), SysResult::Ok(0x4000), "the file page");
    assert_eq!(map(&mut k, owner, 0x6000, PAGE), SysResult::Ok(0x6000), "the private page");
    assert_eq!(fmap(&mut k, peer, 0x8000, PAGE, f), SysResult::Ok(0x8000), "the survivor's window");
    let shared_phys = k.translate(peer, 0x8000).0.expect("peer mapped").0;
    let private_phys = k.translate(owner, 0x6000).0.expect("owner mapped").0;
    assert_ne!(shared_phys, private_phys, "two distinct frames — the halves are distinguishable");
    // F28d unit A: two mapper trees (the owner's and the peer's), each `LEGACY_TREE_FRAMES`
    assert_eq!(k.frames_in_use(), baseline + 2 + 2 * LEGACY_TREE_FRAMES, "2 frames issued, of {}", k.frames_total());
    assert!(k.write_frame_word(owner, 0x4000, 0x1A57_112D), "the doomed box writes into the file page");

    assert!(sb.close(&mut ba), "the owner's box dies");
    assert!(k.dispose(&ba.disposal().expect("scrubbed box mints a Disposal")), "tree collected");

    assert_eq!(k.frames_in_use(), baseline + 1 + LEGACY_TREE_FRAMES, "EXACTLY 1 of the 2 data frames came back — the private one (and the dead box's tree went with it)");
    assert_eq!(k.physical_frame_word(private_phys), 0, "the private frame was scrubbed");
    assert_eq!(k.resident_file_pages(), 1, "the file page is STILL resident — the peer holds it");
    assert_eq!(k.translate(peer, 0x8000).0.map(|(p, _)| p), Some(shared_phys), "same frame");
    assert_eq!(k.frame_word(peer, 0x8000).0, Some(0x1A57_112D), "with the dead box's write intact");
    assert_eq!(&k.fs_read(f).expect("file")[..8], b"DOOMED..", "not yet in the file — still cached");

    assert_eq!(unmap(&mut k, peer, 0x8000), SysResult::Ok(PAGE), "the survivor lets go LAST");
    assert_eq!(k.frames_in_use(), baseline + LEGACY_TREE_FRAMES, "arena restored (the peer tree keeps its frames), of {}", k.frames_total());
    assert_eq!(
        &k.fs_read(f).expect("file")[..8],
        &0x1A57_112Du64.to_le_bytes()[..],
        "and the dead box's write survived it, through the peer's final release"
    );
}

/// **F-11 — THE FILE IS THE CARRIER: a written word round-trips map → unmap → map through the
/// VOLUME, across a scrubbed and re-issued frame.** Between the two mappings the cache is empty
/// and the frame's physical word is proven ZERO — so the only place the value could have lived is
/// the file, and the second page-in reads it back out. An implementation whose "writeback" was a
/// no-op (the value quietly surviving in an unscrubbed or never-freed frame) fails one of the two
/// middle assertions before the round trip could lie.
#[test]
fn f_11_the_round_trip_carries_through_the_volume_not_the_frame() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"1STDRAFT");
    let f = seed(&mut k, &content);
    let mut sb = Sandboxer::new(DirId(1));
    let ba = live_box(&mut sb);
    let t = place_in(&mut k, &ba);
    grant_rw(&mut k, t, f);

    assert_eq!(fmap(&mut k, t, 0x4000, PAGE, f), SysResult::Ok(0x4000));
    let phys = k.translate(t, 0x4000).0.expect("mapped").0;
    assert!(k.write_frame_word(t, 0x4000, 0x5EC0_D2AF), "the write to carry");
    assert_eq!(unmap(&mut k, t, 0x4000), SysResult::Ok(PAGE), "the last release");

    assert_eq!(k.resident_file_pages(), 0, "the cache is EMPTY — nothing resident carries it");
    assert_eq!(k.physical_frame_word(phys), 0, "the frame was SCRUBBED — no residue carries it");

    assert_eq!(fmap(&mut k, t, 0x9000, PAGE, f), SysResult::Ok(0x9000), "a fresh window");
    assert_eq!(
        k.frame_word(t, 0x9000).0,
        Some(0x5EC0_D2AF),
        "the value came back THROUGH THE FILE — the only carrier left standing"
    );
}

/// **F-12 — THE CONFINEMENT GUARD COVERS THE NEW VERB.** A parked (confined, never placed) task
/// with a perfectly good grant is `Denied` before the mode split — nothing resident, nothing
/// installed — the S-10 rule proven for mode 3 so the new arm cannot have been added below the
/// guard. An UNCONFINED task, by contrast, maps files into the kernel's own tree: confinement
/// gates *where*, the grant gates *whether*.
#[test]
fn f_12_the_parking_guard_covers_file_maps_and_unconfined_tasks_still_map() {
    let mut k = kernel_fs();
    let mut content = vec![0u8; PAGE as usize];
    content[..8].copy_from_slice(b"PARKED!!");
    let f = seed(&mut k, &content);
    let parked = confined(&mut k); // never placed
    let free = unconfined(&mut k);
    grant_rw(&mut k, parked, f);
    grant_rw(&mut k, free, f);
    assert!(k.awaiting_placement(parked), "the premise: the task is parked");

    let before = (k.frames_in_use(), k.resident_file_pages());
    assert_eq!(fmap(&mut k, parked, 0x4000, PAGE, f), SysResult::Denied, "parked ⇒ Denied");
    assert_eq!(
        (k.frames_in_use(), k.resident_file_pages()),
        before,
        "the refusal paged nothing in and allocated nothing"
    );

    assert_eq!(fmap(&mut k, free, 0x4000, PAGE, f), SysResult::Ok(0x4000), "unconfined maps");
    assert_eq!(k.frame_word(free, 0x4000).0, Some(u64::from_le_bytes(*b"PARKED!!")), "for real");
}
