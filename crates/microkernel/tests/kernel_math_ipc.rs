// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-3 item 3 (IPC): the REFINEMENT of the endpoint model of `synthyrion_kmath::ipcref` by this crate's real
//! `Send` / `Recv` / `Exit` / revocation paths -- run from this crate so an edit to the dispatcher stales the row.
//! The model's delivery LIVENESS (row V-560) is a property of the model and runs from `synthyrion_kmath`.
#![forbid(unsafe_code)]

mod kmath_admit;
use synthyrion_appreg::KernelAdmit;
use kmath_admit::first_party;


use synthyrion_kmath::ipcref::{prove_ipc_refinement, IpcRefProof, IPC_DEPTH};
use microkernel::Kernel;

fn unconfined(k: &mut Kernel) -> u64 {
    k.spawn_admitted(first_party(), 1)
}

/// **Row V-559** -- the real IPC paths refine the endpoint model: every Send / Recv / Exit / revocation, over
/// every operation sequence of the stated domain (fresh, attenuated, boot-time-then-revoked and forged caps),
/// returns what the model returns and leaves every queue and runnable bit as the model does.
#[test]
fn the_kernel_ipc_paths_refine_the_endpoint_model() {
    match prove_ipc_refinement(*b"synt.kmath.ipcref.refinement.001synt.kmath.ipcref.refinement.001", unconfined) {
        IpcRefProof::Refines { states, steps, depth } => {
            eprintln!("V-559: {states} abstract states, {steps} steps, depth {depth}");
            assert!(depth == IPC_DEPTH && states > 1_000 && steps > states, "states {states}, steps {steps}");
        }
        other => panic!("the kernel's IPC does a step its endpoint model does not allow: {other:#?}"),
    }
}

const SECRET: [u8; 64] = *b"synt.kmath.ipcref.refinement.001synt.kmath.ipcref.refinement.001";

/// **SUITE-SPEED-1: the sharded sweep explores EXACTLY the set the one-thread reference explores.** The reference is the sweep as it was before the change (one thread, one world rebuilt on the default model arena per
/// step); the sharded one runs on 1, 3 and 8 threads on the minimal arena. Equal means: the same proof (same states, same steps, same depth) AND the same visited set, element for element. Depth 2 is as deep as the
/// slow reference can go in a test; the second half pins one thread against many at depth 4 (3,384 states, 41,265 steps: levels of thousands of entries, so every chunk boundary matters). Planted fault: a merge that drops, reorders or
/// double-counts an entry changes the set or the counts -> RED; a kernel that diverges from the model is still `NonRefining` (the full-depth test above, run sharded on every core).
#[test]
fn the_sharded_sweep_explores_exactly_the_set_of_the_one_thread_reference() {
    const REF_DEPTH: usize = 2;
    let (ref_proof, ref_set) = synthyrion_kmath::ipcref::explore_ipc_refinement_reference(SECRET, unconfined, REF_DEPTH);
    let IpcRefProof::Refines { states, steps, depth } = ref_proof.clone() else { panic!("the reference sweep must refine at depth {REF_DEPTH}: {ref_proof:#?}") };
    eprintln!("reference depth {depth}: {states} states, {steps} steps");
    assert!(states > 20 && steps > states, "the equality test must be non-trivial: states {states}, steps {steps}");
    assert_eq!(ref_set.len(), states);
    for threads in [1usize, 3, 8] {
        let (proof, set) = synthyrion_kmath::ipcref::explore_ipc_refinement(SECRET, unconfined, REF_DEPTH, threads);
        assert_eq!(proof, ref_proof, "{threads} threads: the proof (states, steps, depth)");
        assert_eq!(set, ref_set, "{threads} threads: the visited set");
    }
    let (one_proof, one_set) = synthyrion_kmath::ipcref::explore_ipc_refinement(SECRET, unconfined, 4, 1);
    let (many_proof, many_set) = synthyrion_kmath::ipcref::explore_ipc_refinement(SECRET, unconfined, 4, 8);
    assert!(matches!(one_proof, IpcRefProof::Refines { states, steps, .. } if states > 3_000 && steps > states), "depth 4 must be non-trivial: {one_proof:?}");
    assert_eq!(one_proof, many_proof, "depth 4, 1 thread against 8: the proof");
    assert_eq!(one_set, many_set, "depth 4, 1 thread against 8: the visited set");
}
