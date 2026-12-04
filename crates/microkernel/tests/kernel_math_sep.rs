// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-2 (C6): the REFINEMENT of this crate's address-space code to the abstract separation model
//! row V-543 proves disjoint, run from this crate so an edit to `src/space.rs` stales its row. The sweep is
//! `synthyrion_kmath::sep`; see that module for the abstraction function, the coupling invariant and the domain.
//!
//! Also here: the three kernel defects the sweep MEASURED (2026-10-09), each pinned as a concrete regression
//! on the real kernel, so the fix cannot quietly come undone without a named test going red.
#![forbid(unsafe_code)]

mod kmath_admit;
use synthyrion_sandbox::KernelPlace;
use synthyrion_appreg::KernelAdmit;
use kmath_admit::{first_party, sandboxed};


use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_caps::Rights;
use synthyrion_kmath::sep::{prove_refinement, SepDomain, RefineProof, Spawners, FILE_DOMAIN, RESHARE_DOMAIN, ROW_DOMAIN};
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use synthyrion_kfile::KernelFiles;
use microkernel::{Kernel, KERNEL_ASPACE_ROOT, MAP_MODE_ANON, MAP_MODE_FILE, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};

fn confined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(sandboxed(), 1)
}
fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(first_party(), 1)
}
const SP: Spawners = Spawners { confined, unconfined, secret: *b"synt.kmath.sep.refinement.c6.v01synt.kmath.sep.refinement.c6.v01" };

/// **Row (C6 refinement)** -- every concrete step of the real address-space code, from every reachable state
/// of the stated domain, is matched by the model's own steps, and every abstract state satisfies the
/// separation invariant and the holder-count = reference-count coupling.
#[test]
fn space_rs_refines_the_separation_model_v543_proves() {
    let model_states = synthyrion_kmath::sep::abstract_model_proven().expect("V-543's model must itself be proven");
    assert!(model_states > 0, "a vacuous model proof");
    match prove_refinement(ROW_DOMAIN, SP) {
        RefineProof::Refines { states, steps, depth } => {
            assert_eq!(depth, synthyrion_kmath::sep::DEPTH);
            assert!(states > 1_000 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel's address-space code does not refine the separation model: {other:?}"),
    }
}

/// A shallow sweep reports its counts (a quick smoke of the same machinery the row runs at full depth).
#[test]
fn a_shallow_sweep_of_the_row_domain_refines() {
    match prove_refinement(SepDomain { depth: 3, ..ROW_DOMAIN }, SP) {
        RefineProof::Refines { states, steps, .. } => assert!(states > 50 && steps > states),
        other => panic!("{other:?}"),
    }
}


/// **Row V-555 (KERNEL-MATH-3, re-sharing consent)** -- the same refinement, over three boxes, so a page CAN
/// travel on from its owner's named peer to a box the owner never named. Every concrete step must be matched by
/// the model's own steps, and the model now carries the owner of every frame: only the owner may authorize a
/// new holder, and every holder other than the owner must be a peer the owner named. MEASURED before the fix
/// (KM6-D1/D3): the kernel let B publish A's page to C and C attach it; with a third box that step has no model
/// step and this test is RED.
#[test]
fn space_rs_refines_the_model_when_a_page_could_travel_to_a_third_box() {
    match prove_refinement(RESHARE_DOMAIN, SP) {
        RefineProof::Refines { states, steps, depth } => {
            assert_eq!(depth, synthyrion_kmath::sep::RESHARE_DEPTH);
            eprintln!("V-555: {states} concrete states, {steps} steps, depth {depth}");
            assert!(states > 1_000 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel lets a page travel without its owner's consent: {other:?}"),
    }
}

/// **THE FILE DOOR, REFUSED ACROSS THE KERNEL/SANDBOX LINE AND MODELLED EVERYWHERE ELSE** (lane KERNEL-NEXT,
/// 2026-10-09; owner ruling RECOMMENDATIONS-ACCEPTED-1 FILE-DOOR). This test used to PIN the file door as a gap
/// outside the model: the survey of the file domain was required to be `NonRefining`, every witness a file map --
/// any two tasks granted one file shared its frames, the kernel's own tree included. The model now carries file
/// mappings as authorised sharing (the grant is the authority; `sepkernel_model.rs` `Transition::MapFile`) and
/// refuses kernel-tree <-> box file sharing; the kernel refuses the same, and a file page never travels through the
/// share door. So the file domain must now REFINE, at every step, to depth [`synthyrion_kmath::sep::FILE_DEPTH`].
#[test]
fn the_file_door_refines_the_model_and_never_crosses_the_kernel_sandbox_line() {
    match prove_refinement(FILE_DOMAIN, SP) {
        RefineProof::Refines { states, steps, depth } => {
            assert_eq!(depth, synthyrion_kmath::sep::FILE_DEPTH);
            eprintln!("FILE-DOOR: {states} concrete states, {steps} steps, depth {depth}");
            assert!(states > 100 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the file door does not refine the separation model: {other:?}"),
    }
}

// ── the measured defects, as concrete regressions ─────────────────────────────────────────────────────────

const PAGE: u64 = 4096;

struct Fixture {
    k: Kernel,
    sb: Sandboxer,
    boxes: Vec<SessionBox>,
}

fn fixture() -> Fixture {
    let k = Kernel::with_secret(*b"synt.microkernel.c6.findings.v01synt.microkernel.c6.findings.v01");
    let mut sb = Sandboxer::new(DirId(1));
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let boxes = (0..2).map(|_| sb.open_session(&[Permission::Storage], &[Permission::Storage], res)).collect();
    Fixture { k, sb, boxes }
}

fn place(f: &mut Fixture, b: usize) -> u64 {
    let id = confined(&mut f.k);
    assert!(f.k.place(id, &f.boxes[b].placement().expect("live box")));
    id
}

fn call(k: &mut Kernel, id: u64, args: [u64; 4]) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::MapMemory, cap, args })
}

fn share(k: &mut Kernel, owner: u64, virt: u64, peer: u64) -> u64 {
    match call(k, owner, [virt, PAGE, MAP_MODE_SHARE_PUBLISH, peer]) {
        SysResult::Ok(id) => id,
        other => panic!("publish: {other:?}"),
    }
}

/// **KM5-D1** -- a box can never attach the KERNEL's memory. Measured before the fix: an unconfined task
/// mapped a page, published it naming a boxed task, and the attach returned `Ok`, putting one frame in the
/// kernel's tree and the box's.
#[test]
fn a_box_cannot_attach_a_page_of_the_kernels_own_tree() {
    let mut f = fixture();
    let kt = unconfined(&mut f.k);
    let a = place(&mut f, 0);
    assert_eq!(call(&mut f.k, kt, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let sid = share(&mut f.k, kt, 0x4000, a);
    assert_eq!(call(&mut f.k, a, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Denied);
    assert_eq!(f.k.translate(a, 0x8000).0, None, "refused AND nothing installed");
    for (_, (roots, _)) in f.k.frame_holders().0 {
        assert!(!(roots.contains(&KERNEL_ASPACE_ROOT) && roots.len() > 1), "a kernel frame is co-held: {roots:?}");
    }
}

/// **KM5-D2** -- the kernel's tree can never attach a BOX's memory. Measured before the fix: a boxed task
/// published naming an unconfined task, whose attach returned `Ok`.
#[test]
fn the_kernels_tree_cannot_attach_a_boxs_page() {
    let mut f = fixture();
    let kt = unconfined(&mut f.k);
    let a = place(&mut f, 0);
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let sid = share(&mut f.k, a, 0x4000, kt);
    assert_eq!(call(&mut f.k, kt, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Denied);
    assert_eq!(f.k.translate(kt, 0x8000).0, None, "refused AND nothing installed");
}

/// **KM5-D3** -- one frame never sits twice in one tree through the share door, and a full teardown returns
/// every frame. Measured before the fix: two publishes of one region to one peer, both attached, gave the
/// frame reference count 3 over 2 trees, and after both boxes were disposed it never came back.
#[test]
fn a_double_attach_is_refused_and_teardown_returns_every_frame() {
    let mut f = fixture();
    let a = place(&mut f, 0);
    let b = place(&mut f, 1);
    let baseline = f.k.frames_in_use();
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let s1 = share(&mut f.k, a, 0x4000, b);
    let s2 = share(&mut f.k, a, 0x4000, b);
    assert_eq!(call(&mut f.k, b, [0x4000, PAGE, MAP_MODE_SHARE_ATTACH, s1]), SysResult::Ok(0x4000));
    assert_eq!(
        call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, s2]),
        SysResult::Invalid,
        "the frame is already in this tree"
    );
    for (_, (roots, refs)) in f.k.frame_holders().0 {
        assert_eq!(roots.len() as u64, refs, "holder count must equal reference count");
    }
    let Fixture { k, sb, boxes } = &mut f;
    for bx in boxes.iter_mut() {
        assert!(sb.close(bx));
        k.dispose(&bx.disposal().expect("closed"));
    }
    assert_eq!(k.frames_in_use(), baseline, "every frame returned to the arena");
}

// ── KERNEL-MATH-3: re-sharing consent (measured 2026-10-09) ────────────────────────────────────────────────

/// Three live boxes, so a page can travel owner -> peer -> third party.
fn fixture3() -> Fixture {
    let mut f = fixture();
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let b = f.sb.open_session(&[Permission::Storage], &[Permission::Storage], res);
    f.boxes.push(b);
    f
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::Unmap, cap, args: [virt, 0, 0, 0] })
}

/// The physical frame `id` sees at `virt`, if any.
fn frame_at(k: &Kernel, id: u64, virt: u64) -> Option<u64> {
    k.translate(id, virt).0.map(|(p, _)| p)
}

/// **KM6-D1 -- RE-SHARING NEEDS THE OWNER'S CONSENT.** A share carries no "may re-share" right, so the peer
/// that attached an owner's page cannot publish it onward to a third box -- not while the owner still holds
/// it, and not after the owner has let go (the data is still the owner's). Measured before the fix: box B
/// attached box A's page, published it naming box C (`Ok`), and C's attach returned `Ok` -- A's memory in a
/// box A never named.
#[test]
fn a_peer_cannot_reshare_an_attached_page_without_the_owners_consent() {
    let mut f = fixture3();
    let (a, b, c) = (place(&mut f, 0), place(&mut f, 1), place(&mut f, 2));
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let sid = share(&mut f.k, a, 0x4000, b);
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Ok(0x8000));
    let open = f.k.share_count();
    let r = call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_PUBLISH, c]);
    if let SysResult::Ok(onward) = r {
        let got = call(&mut f.k, c, [0xC000, PAGE, MAP_MODE_SHARE_ATTACH, onward]);
        panic!(
            "KM6-D1: B re-published A's page to C ({r:?}); C's attach {got:?}; C sees frame {:?}, A's frame {:?}",
            frame_at(&f.k, c, 0xC000),
            frame_at(&f.k, a, 0x4000)
        );
    }
    assert_eq!(r, SysResult::Denied, "an attached page carries no re-share right");
    assert_eq!(f.k.share_count(), open, "refused AND no share lodged");
    // The owner lets go; B now holds A's frame alone. Still refused.
    assert_eq!(unmap(&mut f.k, a, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_PUBLISH, c]), SysResult::Denied);
    // B's OWN memory is still B's to share: the right is removed from imported pages only.
    assert_eq!(call(&mut f.k, b, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let own = share(&mut f.k, b, 0x4000, c);
    assert_eq!(call(&mut f.k, c, [0x4000, PAGE, MAP_MODE_SHARE_ATTACH, own]), SysResult::Ok(0x4000));
}

/// **KM6-D2 -- AN UNMAPPED REGION'S OPEN SHARES DIE WITH IT** (the share door's own stated rule: "a dead
/// claim check cannot sit in the table and later be replayed against whatever different frames the owner
/// happens to map at that address next"). Measured before the fix: the share was removed only if the page
/// was ABSENT at attach time, so B published its own page to C, unmapped it, attached A's page at the same
/// address, and C's attach of the OLD share returned A's frame -- a re-share laundered through a stale offer.
#[test]
fn an_unmapped_regions_open_shares_die_and_cannot_launder_a_reshare() {
    let mut f = fixture3();
    let (a, b, c) = (place(&mut f, 0), place(&mut f, 1), place(&mut f, 2));
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x8000));
    let stale = share(&mut f.k, b, 0x8000, c);
    assert_eq!(unmap(&mut f.k, b, 0x8000), SysResult::Ok(PAGE));
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let sid = share(&mut f.k, a, 0x4000, b);
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Ok(0x8000));
    let got = call(&mut f.k, c, [0xC000, PAGE, MAP_MODE_SHARE_ATTACH, stale]);
    assert_eq!(
        got,
        SysResult::Invalid,
        "KM6-D2: the stale offer must be gone; C now sees {:?}, A's frame is {:?}",
        frame_at(&f.k, c, 0xC000),
        frame_at(&f.k, a, 0x4000)
    );
    assert_eq!(frame_at(&f.k, c, 0xC000), None);
}

/// **KM6-D3 -- A FRAME IS IN AT MOST TWO TREES** (`space.rs`: "deliberately present in TWO trees"; V-543's
/// model: "sharing is one owner and one named peer, never three trees"). Measured before the fix: the owner
/// published one region to B and again to C, both attached, and one frame sat in three trees.
#[test]
fn one_region_is_shared_with_one_peer_at_a_time() {
    let mut f = fixture3();
    let (a, b, c) = (place(&mut f, 0), place(&mut f, 1), place(&mut f, 2));
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    let to_b = share(&mut f.k, a, 0x4000, b);
    let to_c = share(&mut f.k, a, 0x4000, c);
    assert_eq!(call(&mut f.k, b, [0x4000, PAGE, MAP_MODE_SHARE_ATTACH, to_b]), SysResult::Ok(0x4000));
    let got = call(&mut f.k, c, [0x4000, PAGE, MAP_MODE_SHARE_ATTACH, to_c]);
    let trees = f.k.frame_holders().0.into_values().map(|(r, _)| r.len()).max().unwrap_or(0);
    assert!(trees <= 2, "KM6-D3: C's attach {got:?} put one frame in {trees} trees");
    assert_eq!(got, SysResult::Denied);
    // Once B lets go, the owner's standing offer to C is good again.
    assert_eq!(unmap(&mut f.k, b, 0x4000), SysResult::Ok(PAGE));
    assert_eq!(call(&mut f.k, c, [0x4000, PAGE, MAP_MODE_SHARE_ATTACH, to_c]), SysResult::Ok(0x4000));
}

// ── the file door (lane KERNEL-NEXT, 2026-10-09), as concrete regressions ─────────────────────────────────────

/// A kernel with one seeded file granted to `who`, returning the file id.
fn seed_file(k: &mut Kernel, who: &[u64]) -> u64 {
    k.attach_volume(synthyrion_fs::Volume::new([0x3Du8; 64]));
    let f = k.fs_create().expect("volume attached");
    assert!(k.fs_write(f, 0, &[0x11u8; PAGE as usize]));
    for &t in who {
        assert!(k.grant_file(t, f, Rights::READ.union(Rights::WRITE)));
    }
    f
}

/// The kernel's tree maps a file page first; a box granted the same file is REFUSED the resident page, and nothing
/// is installed. Measured before the fix: `Ok`, one frame in the kernel's tree and the box's.
#[test]
fn a_box_cannot_map_a_file_page_the_kernels_tree_holds() {
    let mut f = fixture();
    let kt = unconfined(&mut f.k);
    let a = place(&mut f, 0);
    let file = seed_file(&mut f.k, &[kt, a]);
    assert_eq!(call(&mut f.k, kt, [0x4000, PAGE, MAP_MODE_FILE, file]), SysResult::Ok(0x4000));
    assert_eq!(call(&mut f.k, a, [0x8000, PAGE, MAP_MODE_FILE, file]), SysResult::Denied);
    assert_eq!(f.k.translate(a, 0x8000).0, None, "refused AND nothing installed");
}

/// The reverse: a box maps first, and the kernel's tree is refused.
#[test]
fn the_kernels_tree_cannot_map_a_file_page_a_box_holds() {
    let mut f = fixture();
    let kt = unconfined(&mut f.k);
    let a = place(&mut f, 0);
    let file = seed_file(&mut f.k, &[kt, a]);
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_FILE, file]), SysResult::Ok(0x4000));
    assert_eq!(call(&mut f.k, kt, [0x8000, PAGE, MAP_MODE_FILE, file]), SysResult::Denied);
    assert_eq!(f.k.translate(kt, 0x8000).0, None, "refused AND nothing installed");
}

/// Box-to-box file sharing STAYS (the ruling refuses only the kernel/sandbox crossing): two granted boxes map one
/// frame, and the page cache's one copy is what both see.
#[test]
fn two_granted_boxes_share_one_file_frame() {
    let mut f = fixture();
    let a = place(&mut f, 0);
    let b = place(&mut f, 1);
    let file = seed_file(&mut f.k, &[a, b]);
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_FILE, file]), SysResult::Ok(0x4000));
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_FILE, file]), SysResult::Ok(0x8000));
    let (pa, pb) = (f.k.translate(a, 0x4000).0.expect("a maps").0, f.k.translate(b, 0x8000).0.expect("b maps").0);
    assert_eq!(pa, pb, "one file page, one frame");
}

/// A file page never travels through the share door: a box publishes its file-backed region to a peer box that has
/// NO grant for the file, and the attach is refused -- the volume never granted that peer the file.
#[test]
fn a_file_page_cannot_be_laundered_through_the_share_door() {
    let mut f = fixture();
    let a = place(&mut f, 0);
    let b = place(&mut f, 1);
    let file = seed_file(&mut f.k, &[a]);
    assert_eq!(call(&mut f.k, a, [0x4000, PAGE, MAP_MODE_FILE, file]), SysResult::Ok(0x4000));
    let sid = share(&mut f.k, a, 0x4000, b);
    assert_eq!(call(&mut f.k, b, [0x8000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Denied);
    assert_eq!(f.k.translate(b, 0x8000).0, None, "refused AND nothing installed");
}

/// **SUITE-SPEED-5: the parallel lean-arena sweep explores EXACTLY what the one-thread default-arena sweep (the sweep as it was) explores**, in all three domains at a depth the slow
/// reference can reach in a test: the same proof (states, steps, depth) AND the same visited set, element for element, on 1 and 8 threads, both stopping at the first witness and as a
/// survey; and, for the row domain, 1 thread against 8 one level deeper. The lean arena (`LEAN_ARENA_FRAMES`) is asserted adequate on every step (never more than half used). Planted fault: a merge that
/// drops, reorders or double-counts an entry changes the set or the counts -> RED.
#[test]
fn the_parallel_lean_sweep_explores_exactly_the_set_of_the_serial_default_arena_sweep() {
    use synthyrion_kmath::sep::{explore_refinement_reference, explore_refinement_survey};
    for (name, domain) in [("row", SepDomain { depth: 3, ..ROW_DOMAIN }), ("reshare", SepDomain { depth: 3, ..RESHARE_DOMAIN }), ("file", SepDomain { depth: 2, ..FILE_DOMAIN })] {
        let (ref_proof, _, ref_set) = explore_refinement_reference(domain, SP, true);
        let RefineProof::Refines { states, steps, depth } = ref_proof.clone() else { panic!("{name}: the reference must refine: {ref_proof:?}") };
        eprintln!("{name} reference depth {depth}: {states} states, {steps} steps");
        assert!(states > 20 && steps > states, "{name}: non-trivial: states {states}, steps {steps}");
        assert_eq!(ref_set.len(), states);
        for threads in [1usize, 8] {
            let (proof, found, set) = explore_refinement_survey(domain, SP, true, threads);
            assert_eq!(proof, ref_proof, "{name}, {threads} threads: the proof");
            assert_eq!(set, ref_set, "{name}, {threads} threads: the visited set");
            assert!(found.is_empty());
            let (survey_proof, survey_found, survey_set) = explore_refinement_survey(domain, SP, false, threads);
            assert_eq!(survey_proof, ref_proof, "{name}, {threads} threads, survey: the proof");
            assert!(survey_found.is_empty() && survey_set == ref_set, "{name}, {threads} threads, survey: the set");
        }
        if name == "row" {
            let deeper = SepDomain { depth: domain.depth + 1, ..domain };
            let (one_proof, _, one_set) = explore_refinement_survey(deeper, SP, true, 1);
            let (many_proof, _, many_set) = explore_refinement_survey(deeper, SP, true, 8);
            assert_eq!(one_proof, many_proof, "{name} depth {}: 1 thread against 8: the proof", deeper.depth);
            assert_eq!(one_set, many_set, "{name} depth {}: 1 thread against 8: the visited set", deeper.depth);
        }
    }
}
