// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` or `benches/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in
// this crate's `src/lib.rs` is an INNER attribute and reaches none of it. `forbid` — unlike
// `deny` — cannot be lifted by an inner `#[allow(unsafe_code)]`. Swept 2026-08-21, lane DW.
#![forbid(unsafe_code)]

//! TIER 2 — CONNECTION: the sandbox composition wired to the real `synthyrion_vmm` address spaces it hands out.
//! A banking sub-sandbox's private page is mapped in its own address space and is unaddressable from the
//! parent browser box — memory isolation proven by translation across two genuine page tables.

use synthyrion_sandbox::Sandboxer;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_vmm::{PRESENT, WRITABLE};

extern crate alloc;

fn cap(mem: u64) -> ResourceCap {
    ResourceCap { mem_bytes: mem, cpu_shares: 100, io_bps: 1 << 20 }
}

#[test]
fn a_banking_boxs_page_is_unaddressable_from_the_browser() {
    let mut sb = Sandboxer::new(DirId(1));
    let rights = alloc::vec![Permission::Cookies, Permission::Host("*".into())];
    let mut browser = sb.open_session(&rights, &rights, cap(64 << 20));
    let mut bank = sb.open_sensitive(&browser, &[Permission::Cookies], cap(8 << 20));

    let va: u64 = 0x0000_0000_0041_0000;
    bank.address_space().map(va, 0x00CC_0000, PRESENT | WRITABLE).ok();
    assert_eq!(bank.address_space().translate(va).map(|(p, _)| p), Some(0x00CC_0000));
    assert!(browser.address_space().translate(va).is_none(), "cross-box memory read is impossible");
}

// ─────────────────────────────────────────────────────────────────────────────────────────────────
// TIER 2 — NEGATIVE HALF (WD-N5 batch 7). A REFUSED SECOND TEARDOWN, AND THE LEDGER IT MUST NOT FORGET
// ─────────────────────────────────────────────────────────────────────────────────────────────────
//
// SCOPE conjunct violated: **OBJECT** — *which box* is still tearable down. `Sandboxer::close` is
// one-shot: "returns `true` the first time and `false` afterwards" (`src/lib.rs:370`). A box that
// has already been scrubbed is not a subject for a second teardown.
//
// # THE CRATE ASSERTS INTACTNESS AFTER THIS REFUSAL — OVER REACHABILITY NOW, NOT OVER THE LEDGER
//
// `tests/proofs.rs:516` runs exactly this refusal (`if sbx.close(&mut victim_box) { return false }`)
// and then checks, over 5 worlds: the victim's mappings, its permissions, the grants naming it in
// both directions, and every survivor's maps / permissions / reach matrix (`:519-555`). That is a
// thorough intactness claim — and **every one of its readings is of the reachability state as it
// stands right now.**
//
// The residue this refusal can leave is not in reachability. `Sandboxer` keeps `issued`, the list of
// every grant it has handed out, and the doc says why it must exist: `Confinement` "cannot enumerate
// its own grants, so teardown would have no way to withdraw the ones naming a closing box — and a
// reused directory id would inherit its reach" (`src/lib.rs:258-261`). A refused close that forgets
// that ledger changes NOTHING about who may reach whom today. It changes what the NEXT teardown is
// able to withdraw — and P9 closes exactly one box per world, so it never asks a second one.
//
// So the noun is **the withdrawal ledger**, and because it is private the claim is stated through
// its only observable consequence: after the refused close, a teardown of a DIFFERENT box must still
// revoke every grant naming that box, while leaving the grants between the survivors alone.
//
// # WD-24.1 CHECKED FIRST, AND ONE REFUSAL REJECTED FOR IT
//
// `SessionBox::placement` also refuses (`None` once scrubbed, `src/lib.rs:174`) — and its receiver
// is `&self`. An intactness assertion around it cannot fail; the borrow checker has already
// discharged it. Its return value is read at `src/lib.rs:476` and in
// `synthyrion_proc/tests/confinement_enforced.rs:118`, and that is the right and only claim for it.
// `close` is the crate's refusing MUTATOR, and it is the one this test targets.
//
// # PROVEN ABLE TO FAIL (probe, 2026-08-06)
//
// Planted in `src/lib.rs::close`: the already-scrubbed refusal clears `self.issued` before returning.
// Every returned value is identical `false`; the whole reach matrix, every mapping and every
// permission are bit-identical at the moment of the refusal, so P9 does not move.
//   lib unit 6/6 GREEN · grouping 1/1 GREEN · proofs 11/11 GREEN (P9 among them) · doctests 2/2
//   GREEN · connection RED, all 24 reachable worlds reporting.

const BOXES: usize = 4;

#[test]
fn a_refused_teardown_must_not_cost_the_next_one_its_withdrawals() {
    let rights = alloc::vec![Permission::Storage, Permission::Cookies];

    // ── THE REFUSAL CANDIDATE SET — asserted twice, as arithmetic and as a literal ──────────────
    //   one world per ordered pair (already-torn-down victim v, next-torn-down box w), v != w,
    //   and in each world the scrubbed box is offered for teardown THREE more times.
    let worlds: Vec<(usize, usize)> =
        (0..BOXES).flat_map(|v| (0..BOXES).filter(move |&w| w != v).map(move |w| (v, w))).collect();
    const RECLOSES: usize = 3;
    assert_eq!(worlds.len() * RECLOSES, BOXES * (BOXES - 1) * 3, "the denominator, as arithmetic");
    assert_eq!(worlds.len() * RECLOSES, 36, "36 refused teardowns — a silent shrink fails here");

    let mut violations: Vec<String> = Vec::new();
    let mut refused = 0usize;

    for (v, w) in worlds.iter().copied() {
        let mut sbx = Sandboxer::new(DirId(1));
        let mut boxes: Vec<_> =
            (0..BOXES).map(|_| sbx.open_session(&rights, &rights, cap(32 << 20))).collect();
        // Every ordered pair granted, so teardown always has something to withdraw AND something it
        // must leave alone. Without the second kind the locality half is vacuous by domain.
        for i in 0..BOXES {
            for j in 0..BOXES {
                if i != j {
                    sbx.grant_reach(&boxes[i], &boxes[j]);
                }
            }
        }
        // PREMISE — the world is fully connected before anything is torn down.
        for i in 0..BOXES {
            for j in 0..BOXES {
                if i != j && !sbx.can_reach(&boxes[i], &boxes[j]) {
                    violations.push(format!("world({v},{w}) PREMISE: {i}->{j} not granted"));
                }
            }
        }

        // The first teardown, which must work — and must withdraw v's grants, or the mechanism the
        // claim below is about was never running.
        if !sbx.close(&mut boxes[v]) {
            violations.push(format!("world({v},{w}) PREMISE: the first close was refused"));
        }
        for i in (0..BOXES).filter(|&i| i != v) {
            if sbx.can_reach(&boxes[i], &boxes[v]) || sbx.can_reach(&boxes[v], &boxes[i]) {
                violations.push(format!("world({v},{w}) PREMISE: {i}<->{v} survived teardown"));
            }
        }

        // ── THE REFUSALS ───────────────────────────────────────────────────────────────────────
        let reach_before: Vec<Vec<bool>> = (0..BOXES)
            .map(|i| (0..BOXES).map(|j| sbx.can_reach(&boxes[i], &boxes[j])).collect())
            .collect();
        for _ in 0..RECLOSES {
            // CLAIM 1 — it was refused.
            if sbx.close(&mut boxes[v]) {
                violations.push(format!("world({v},{w}): a scrubbed box was torn down AGAIN"));
            }
            refused += 1;
            // CLAIM 2 — the weak half, which `proofs.rs:519-555` already makes. Kept so it cannot
            // regress, and stated here so the strong claim below is visibly not the same claim.
            if !boxes[v].is_scrubbed() {
                violations.push(format!("world({v},{w}): the box un-scrubbed itself"));
            }
            let now: Vec<Vec<bool>> = (0..BOXES)
                .map(|i| (0..BOXES).map(|j| sbx.can_reach(&boxes[i], &boxes[j])).collect())
                .collect();
            if now != reach_before {
                violations.push(format!("world({v},{w}): the refusal moved reachability"));
            }
        }

        // ── CLAIM 3, THE NOUN: the NEXT teardown still has its withdrawals ──────────────────────
        if !sbx.close(&mut boxes[w]) {
            violations.push(format!("world({v},{w}): the next close was refused"));
        }
        for i in (0..BOXES).filter(|&i| i != w) {
            if sbx.can_reach(&boxes[i], &boxes[w]) || sbx.can_reach(&boxes[w], &boxes[i]) {
                violations.push(format!(
                    "world({v},{w}): a refused teardown of box {v} cost box {w}'s teardown its \
                     withdrawal — grant {i}<->{w} survived a box that no longer exists"
                ));
            }
        }
        // LOCALITY — and the survivors' grants to each other are untouched, so "revoke everything"
        // does not pass this test either.
        let survivors: Vec<usize> = (0..BOXES).filter(|&i| i != v && i != w).collect();
        for &s1 in &survivors {
            for &s2 in &survivors {
                if s1 != s2 && !sbx.can_reach(&boxes[s1], &boxes[s2]) {
                    violations.push(format!(
                        "world({v},{w}): teardown revoked survivor grant {s1}->{s2}"
                    ));
                }
            }
        }
    }
    assert_eq!(refused, 36, "every candidate was offered and refused");
    assert!(
        violations.is_empty(),
        "a refused teardown must leave the next one whole; {} violation(s): {:#?}",
        violations.len(),
        violations
    );

    // ── CONTROL — teardown is still a real teardown, or "it refused" is satisfied by a manager
    // that refuses everything ──────────────────────────────────────────────────────────────────
    let mut sbx = Sandboxer::new(DirId(1));
    let a = sbx.open_session(&rights, &rights, cap(32 << 20));
    let mut b = sbx.open_session(&rights, &rights, cap(32 << 20));
    sbx.grant_reach(&a, &b);
    assert!(sbx.can_reach(&a, &b), "CONTROL: an explicit grant opens the share");
    assert!(sbx.close(&mut b), "CONTROL: a live box is still torn down");
    assert!(b.is_scrubbed(), "CONTROL: and it says so");
    assert!(!sbx.can_reach(&a, &b), "CONTROL: and the grant naming it is withdrawn");
}
