// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Tests of `sep.rs`: the generic-frame system conforms to the REAL `sepkernel_model` (the file V-543 proves and
//! V-551/V-555/V-561 refine against, included by path), the properties are proved, and the plants are convicted.

#[path = "../../ext_sepkernel_model.rs"]
#[allow(dead_code, clippy::duplicate_mod)] // loaded again on purpose: the conformance test compiles the model file a second time, independently of sep.rs
mod smodel;

use std::collections::{BTreeSet, VecDeque};

use super::sep::{model, Plant};
use super::{convicted_by, run};
use crate::ind::term::Evaluator;
use smodel::{step, State, Transition, BOX_A, BOX_B, BOX_C, FILE_OWNER, FRAMES, GRANTED, KERNEL_ROOT};

const ROOTS: [u64; 4] = [KERNEL_ROOT, BOX_A, BOX_B, BOX_C];

fn menu() -> Vec<Transition> {
    let mut v = Vec::new();
    for root in ROOTS {
        for frame in 0..FRAMES {
            v.push(Transition::MapAnon { root, frame });
            v.push(Transition::Unmap { root, frame });
            v.push(Transition::MapFile { root, frame });
        }
    }
    for owner in [BOX_A, BOX_B, BOX_C] {
        for peer in [BOX_A, BOX_B, BOX_C] {
            if owner == peer {
                continue;
            }
            v.push(Transition::Publish { owner, peer });
            for frame in 0..FRAMES {
                v.push(Transition::Attach { owner, peer, frame });
            }
        }
    }
    v
}

/// The generic frame's variables read out of the model state: `[org, org_holds, nk, nb, refs, named, agr]`.
fn project(s: &State, f: u64) -> Vec<u128> {
    let holders = s.held_by(f);
    let org = if holders.is_empty() { 0 } else { s.origin.get(&f).copied().unwrap_or(0) };
    let org_holds = org != FILE_OWNER && holders.contains(&org);
    let nk = holders.contains(&KERNEL_ROOT);
    let nb = holders.iter().filter(|&&h| h >= BOX_A).count();
    let named = org == FILE_OWNER || holders.iter().all(|&h| h == org || s.published.contains(&(org, h)));
    let agr = org != FILE_OWNER || holders.iter().all(|h| s.granted.contains(h));
    vec![org as u128, org_holds as u128, nk as u128, nb as u128, holders.len() as u128, named as u128, agr as u128]
}

/// `(op, r, o, pub, g, fresh, pub_org)` for a model transition acting on `s`.
fn inputs_for(s: &State, t: Transition) -> Option<Vec<u128>> {
    Some(match t {
        Transition::MapAnon { root, .. } => vec![0, root as u128, 0, 0, 0, 0, 0],
        Transition::Unmap { root, frame } => {
            let org = s.origin.get(&frame).copied().unwrap_or(0);
            if org == FILE_OWNER {
                vec![5, root as u128, 0, 0, 0, 0, 0]
            } else if root == org {
                vec![1, root as u128, 0, 0, 0, 0, 0]
            } else {
                vec![2, root as u128, 0, 0, 0, 0, 0]
            }
        }
        Transition::Attach { owner, peer, .. } => {
            let published = s.published.contains(&(owner, peer));
            vec![3, peer as u128, owner as u128, published as u128, 0, 0, 0]
        }
        Transition::MapFile { root, frame } => {
            let g = s.granted.contains(&root);
            let fresh = !s.held_by(frame).contains(&root);
            vec![4, root as u128, 0, 0, g as u128, fresh as u128, 0]
        }
        Transition::Publish { .. } => return None,
    })
}

fn frame_of(t: Transition) -> Option<u64> {
    match t {
        Transition::MapAnon { frame, .. } | Transition::Unmap { frame, .. } | Transition::Attach { frame, .. } | Transition::MapFile { frame, .. } => Some(frame),
        Transition::Publish { .. } => None,
    }
}

/// **Conformance over the model's WHOLE reachable space.** Every reachable state of `sepkernel_model` (breadth first to fixpoint),
/// every transition of its menu: the acted frame's successor projection is exactly what the generic-frame system computes; the other
/// frames' projections are untouched (frame locality, measured); and the three operations whose refusal the system can decide
/// (map, attach, map_file) are refused by the system exactly when the model refuses them.
#[test]
fn sep_frame_system_conforms_to_the_real_separation_model() {
    let (m, f) = model(Plant::None);
    let mut roots = vec![f.enabled];
    roots.extend(f.succ.iter().copied());
    let mut ev = Evaluator::new(&m.sys.ctx, &roots);
    let mut start = State::empty();
    start.granted = GRANTED.into_iter().collect();
    let mut seen: BTreeSet<State> = BTreeSet::new();
    let mut q: VecDeque<State> = VecDeque::new();
    seen.insert(start.clone());
    q.push_back(start);
    let menu = menu();
    let (mut checked, mut refusals) = (0usize, 0usize);
    while let Some(s) = q.pop_front() {
        for &t in &menu {
            let next = step(&s, t);
            if let Some(ref n) = next {
                if seen.insert(n.clone()) {
                    q.push_back(n.clone());
                }
            }
            // frame locality: every frame other than the acted one projects identically (Publish: named may only turn true)
            if let Some(n) = &next {
                for fr in 0..FRAMES {
                    if Some(fr) != frame_of(t) {
                        let (b, a) = (project(&s, fr), project(n, fr));
                        assert_eq!(b, a, "frame {fr} changed by an operation on another frame: {t:?}");
                    }
                }
            }
            let (Some(fr), Some(inp)) = (frame_of(t), inputs_for(&s, t)) else { continue };
            let before = project(&s, fr);
            let out = ev.run(&before, &inp, &before);
            let enabled = out[0] == 1;
            let is_unmap = matches!(t, Transition::Unmap { .. });
            match &next {
                Some(n) => {
                    assert!(enabled, "the system refuses a step the model takes: {t:?} on {}", smodel::render(&s));
                    let after = project(n, fr);
                    let got: Vec<u128> = out[1..].to_vec();
                    assert_eq!(got, after, "successor mismatch for {t:?}: before {before:?}");
                    checked += 1;
                }
                None => {
                    if !is_unmap {
                        assert!(!enabled, "the system takes a step the model refuses: {t:?} on {} (frame {fr})", smodel::render(&s));
                        refusals += 1;
                    }
                }
            }
        }
    }
    eprintln!("sep conformance: {} reachable model states, {checked} steps matched, {refusals} refusals matched", seen.len());
    assert!(seen.len() > 1000 && checked > 10_000 && refusals > 10_000);
}

#[test]
fn sep_properties_are_proved_for_any_frame_root_and_box_count() {
    let p = run(model(Plant::None).0).expect("sep proved");
    eprintln!("sep.frame: {p:?}");
    assert_eq!(p.props.len(), 8);
}

#[test]
fn sep_plants_are_refuted() {
    let mut covered = std::collections::BTreeSet::new();
    for (plant, must_name) in [
        (Plant::ConsentGuardRemoved, "sep.consent_named"),
        (Plant::FileDoorOpen, "sep.file_door_one_side"),
        (Plant::UngrantedJoin, "sep.file_holders_granted"),
        (Plant::AttachNoRef, "sep.refs_match_holders"),
        (Plant::AllocHeldFrame, "sep.alloc_only_free_frame"),
        (Plant::AttachToKernel, "sep.kernel_box_disjoint"),
        (Plant::AttachNotSole, "sep.anon_holders_bounded"),
    ] {
        let v = convicted_by(model(plant).0).expect("solver");
        eprintln!("{plant:?}: convicted by {v:?}");
        assert!(v.iter().any(|n| n == must_name), "the plant must be convicted by `{must_name}`, got: {v:?}");
        covered.extend(v);
    }
    super::assert_plant_coverage(&model(Plant::None).0.props, &covered);
}
