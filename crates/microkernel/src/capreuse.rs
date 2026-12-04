// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! CAP-REUSE-1 (SECURITY, defence in depth): a capability of a dead object never reaches a NEW object that takes the same key, whatever a creation path did or did not reserve.
//!
//! Severity: not reachable in production (object ids carry a monotone creation sequence and exhaustion refuses creation); defence in depth so safety no longer rests on id uniqueness alone.
//! Two layers: (A) a task's `Task`-kind epoch slot is reserved AT BIRTH (the new life starts at the floor, so a stale `Task` capability reads `Revoked` at once); (B-lite) `Kernel::cap_verify` accepts a
//! `Dead` capability only when no live object exists at its (kind, id). The `Endpoint` capabilities over a task id (a slot only at first mint) rely on (B-lite).
//!
//! Planted faults (cargo features, never shipped): `plant_task_birth_no_reserve` (no slot at birth), `plant_verify_dead_without_liveness` (the net removed); both together reopen the hole.
#![allow(deprecated)] // the retained boot-task `spawn` is the cheapest way to make a plain task; these tests are about capabilities, not admission
use crate::epochs::CapStatus;
use crate::*;
use synthyrion_abi::{SealedRequest, Syscall};
use synthyrion_caps::Rights;

fn kernel(tag: u8) -> Kernel {
    let mut secret = *b"synt.microkernel.cap.reuse.k0000synt.microkernel.cap.reuse.k0000";
    secret[31] = tag;
    Kernel::with_secret(secret)
}

/// **A task with an id that comes back (production never does this; a test can rewind the counter).** Mint the task capability and the endpoint capabilities (WRITE, READ) of T; retire T. All read `Dead` and a
/// use answers `Invalid`. The id is rewound and a new task takes it. Now: the old `Task` capability reads `Revoked` (layer A: the new life's slot started at the floor); the old `Endpoint` capabilities still read
/// `Dead` (no slot yet) but `cap_verify` REFUSES them because a live task exists at that id (layer B-lite); and every operation with any of the three is refused by name (`Denied`): restart, send, receive, exit.
/// Planted faults: `plant_task_birth_no_reserve` -> the `Revoked` assertion is RED; `plant_verify_dead_without_liveness` AND `plant_task_birth_no_reserve` together -> the operations get through: RED.
#[test]
fn a_dead_tasks_capabilities_cannot_reach_a_reused_id() {
    let mut k = kernel(1);
    let (t, peer) = (k.spawn(), k.spawn());
    let (cap_t, cap_w, cap_r) = (k.sealed_task_cap(t, Rights::WRITE), k.sealed_endpoint_cap(t, Rights::WRITE), k.sealed_endpoint_cap(t, Rights::READ));
    for c in [&cap_t, &cap_w, &cap_r] {
        assert_eq!(k.cap_authority.status(c), CapStatus::Valid, "valid while the task lives");
    }
    k.retire_task(t);
    for c in [&cap_t, &cap_w, &cap_r] {
        assert_eq!(k.cap_authority.status(c), CapStatus::Dead, "a dead object's capability reads Dead");
        assert!(k.cap_verify(c), "and verifies while nothing lives at its id: the dispatch then finds no object");
    }
    assert_eq!(k.restart_task(&cap_t), SysResult::Invalid, "and a use of it is refused as naming no object");
    // the id comes back
    k.next_id = t;
    let t2 = k.spawn();
    assert_eq!(t2, t, "the new task has the old task's exact id");
    assert_eq!(k.cap_authority.status(&cap_t), CapStatus::Revoked, "layer A: the new life's Task slot started at the floor, so the old Task capability reads Revoked from the first instant");
    for c in [&cap_t, &cap_w, &cap_r] {
        assert!(!k.cap_verify(c), "layer B-lite: with a live task at the id, no stale capability verifies");
    }
    assert_eq!(k.restart_task(&cap_t), SysResult::Denied, "restart with the old task capability");
    assert_eq!(k.syscall_sealed(peer, SealedRequest { call: Syscall::Send, cap: cap_w, args: [7, 0, 0, 0] }), SysResult::Denied, "send with the old endpoint capability");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Recv, cap: cap_r, args: [0; 4] }), SysResult::Denied, "receive with the old endpoint capability");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Exit, cap: cap_t, args: [0; 4] }), SysResult::Denied, "exit with the old task capability");
    assert!(k.tasks.contains_key(&t2), "the new task survived every attempt");
    let fresh = k.sealed_endpoint_cap(t2, Rights::WRITE);
    assert!(k.cap_verify(&fresh), "its own fresh capability verifies");
    assert_eq!(k.syscall_sealed(peer, SealedRequest { call: Syscall::Send, cap: fresh, args: [8, 0, 0, 0] }), SysResult::Ok(0), "and works");
}

/// **LAYER A ALONE: a dead task's `Task` capability is revoked the instant its id is reused.** The new life's `Task` slot was reserved at birth (at the floor), so the old capability reads `Revoked` and every use
/// is refused by name, with no help from the liveness net. Planted faults: `plant_task_birth_no_reserve` -> RED (it reads `Dead`); `plant_verify_dead_without_liveness` ALONE -> stays GREEN (layer A still revokes it).
#[test]
fn a_dead_tasks_task_capability_is_revoked_at_once_when_its_id_is_reused() {
    let mut k = kernel(6);
    let t = k.spawn();
    let cap_t = k.sealed_task_cap(t, Rights::WRITE);
    k.retire_task(t);
    assert_eq!(k.cap_authority.status(&cap_t), CapStatus::Dead, "dead while nothing lives at the id");
    k.next_id = t;
    let t2 = k.spawn();
    assert_eq!(t2, t, "the new task has the old task's exact id");
    assert_eq!(k.cap_authority.status(&cap_t), CapStatus::Revoked, "layer A: the new life's slot started at the floor");
    assert_eq!(k.restart_task(&cap_t), SysResult::Denied, "restart with the old task capability");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Exit, cap: cap_t, args: [0; 4] }), SysResult::Denied, "exit with the old task capability");
    assert!(k.tasks.contains_key(&t2), "the new task survived");
}

/// **LAYER B-LITE ALONE: a dead task's ENDPOINT capabilities are refused while a live task holds the id.** An `Endpoint` capability over a task id has no slot until its first mint, so it still reads `Dead` after
/// the id is reused; only the liveness net refuses it. Send and receive through the sealed gate, and the plain check, are all refused (`Denied`); the new task's own fresh capability works. Planted faults:
/// `plant_verify_dead_without_liveness` ALONE -> RED (send and receive get through); `plant_task_birth_no_reserve` alone -> stays GREEN (this half never depended on the birth reserve).
#[test]
fn a_dead_tasks_endpoint_capabilities_are_refused_by_the_net_when_its_id_is_reused() {
    let mut k = kernel(7);
    let (t, peer) = (k.spawn(), k.spawn());
    let (cap_w, cap_r) = (k.sealed_endpoint_cap(t, Rights::WRITE), k.sealed_endpoint_cap(t, Rights::READ));
    k.retire_task(t);
    k.next_id = t;
    let t2 = k.spawn();
    assert_eq!(t2, t);
    for c in [&cap_w, &cap_r] {
        assert_eq!(k.cap_authority.status(c), CapStatus::Dead, "an endpoint capability has no slot until its first mint: it still reads Dead");
        assert!(!k.cap_verify(c), "and the liveness net refuses it: a live task holds the id");
    }
    assert_eq!(k.syscall_sealed(peer, SealedRequest { call: Syscall::Send, cap: cap_w, args: [7, 0, 0, 0] }), SysResult::Denied, "send with the old endpoint capability");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Recv, cap: cap_r, args: [0; 4] }), SysResult::Denied, "receive with the old endpoint capability");
    assert!(k.inbox_snapshot(t2).is_some_and(|v| v.is_empty()), "nothing reached the new task");
    let fresh = k.sealed_endpoint_cap(t2, Rights::WRITE);
    assert!(k.cap_verify(&fresh), "the new task's own capability verifies");
    assert_eq!(k.syscall_sealed(peer, SealedRequest { call: Syscall::Send, cap: fresh, args: [8, 0, 0, 0] }), SysResult::Ok(0), "and works");
}

/// **Every task creation path reserves at birth.** A new task's `Task` slot exists BEFORE any capability is minted over it: the table grows by exactly one slot per spawn (the heap-row path `spawn`, the
/// real-time path `spawn_rt`). Planted fault `plant_task_birth_no_reserve` -> RED. (The retype path `RetypeKind::Task` is pinned in `tests/cap_reuse.rs`.)
#[test]
fn a_new_task_has_its_epoch_slot_before_any_capability_exists() {
    let mut k = kernel(2);
    let before = k.epoch_slots();
    let a = k.spawn();
    assert_eq!(k.epoch_slots(), before + 1, "spawn reserved the Task slot at birth");
    let b = k.spawn_rt(10, 100);
    assert_eq!(k.epoch_slots(), before + 2, "spawn_rt reserved it too");
    assert!(k.tasks.contains_key(&a) && k.tasks.contains_key(&b));
}

/// **A task that cannot be given its slot is not made, by name.** The table is filled to its capacity with other keys; the next spawn is REFUSED (the id counter does not move, nothing is queued) and counted
/// `Limit::EpochSlots`.
#[test]
fn a_task_is_refused_at_birth_when_the_epoch_table_is_full() {
    let mut k = kernel(3);
    let mut id = 1u64 << 50;
    while k.cap_authority.reserve_object(synthyrion_caps::ObjKind::Memory, id) {
        id += 1;
    }
    let (next, queued) = (k.next_id, k.run_queue_len());
    assert_eq!(k.spawn(), NO_TASK, "the task is refused");
    assert_eq!(k.next_id, next, "no id was consumed");
    assert_eq!(k.run_queue_len(), queued, "nothing was queued");
    assert_eq!(k.limit_refusals(Limit::EpochSlots), 1, "and the refusal is counted by name");
}

/// **CAPACITY (the row `task and endpoint ids` is MAX_TASKS ids, and an id can take a `Task` AND an `Endpoint` slot):** fill every task the kernel can hold, mint both capabilities over each, and require no
/// refusal. The slots used are reported; `reserve at birth` makes the `Task` half unconditional for every task, the `Endpoint` half stays lazy (first mint), so the worst case (both, every task) is what it
/// was before this change: 2 slots per id, absorbed by the table's other rows, which are not all full at once.
#[test]
fn a_full_task_table_with_both_capabilities_minted_is_never_refused() {
    let mut secret = *b"synt.microkernel.cap.reuse.k0000synt.microkernel.cap.reuse.k0000";
    secret[31] = 4;
    let mut k = Kernel::with_secret_model_boot_reserve(secret, DEFAULT_MODEL_ARENA_FRAMES, MAX_TASKS);
    let mut tasks = Vec::new();
    loop {
        let t = k.spawn();
        if t == NO_TASK || tasks.len() >= MAX_TASKS {
            break;
        }
        tasks.push(t);
    }
    assert!(tasks.len() > 1000, "a useful number of tasks fit ({})", tasks.len());
    for &t in &tasks {
        let (a, b) = (k.sealed_task_cap(t, Rights::WRITE), k.sealed_endpoint_cap(t, Rights::WRITE));
        assert!(k.cap_verify(&a) && k.cap_verify(&b), "task {t}: both capabilities verify");
    }
    assert_eq!(k.epoch_refused_mints(), 0, "no mint was refused");
    assert_eq!(k.limit_refusals(Limit::EpochSlots), 0, "no task was refused at birth");
    assert!(k.epoch_slots() >= 2 * tasks.len(), "the slots used: {} for {} tasks (2 per id)", k.epoch_slots(), tasks.len());
    println!("CAPACITY: {} tasks, {} epoch slots of {} (EPOCH_CAP)", tasks.len(), k.epoch_slots(), crate::limits::EPOCH_CAP);
}

// ================================ STRUCTURAL CENSUS (a new creation path or id counter fails here until it is listed with its check) ================================

fn non_test_source(file: &str) -> String {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/").to_string() + file;
    let s = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    // remove only each INLINE test module's own brace-balanced span (`#[cfg(test)]` then `mod name {` through its matching `}`): the code AFTER a test module stays scanned (a cut at the first module hid it)
    without_inline_test_modules(&s)
}

/// The byte index of the `}` that closes the `{` at `open` (string and char literals skipped), or None.
fn matching_brace(s: &str, open: usize) -> Option<usize> {
    let b = s.as_bytes();
    let (mut depth, mut i) = (0i32, open);
    while i < b.len() {
        match b[i] {
            b'"' => {
                i += 1;
                while i < b.len() && b[i] != b'"' {
                    if b[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
            }
            b'\'' => {
                // a char literal ('x', '\n', '{') versus a lifetime ('a)
                if i + 1 < b.len() && b[i + 1] == b'\\' {
                    i += 2;
                    while i < b.len() && b[i] != b'\'' {
                        i += 1;
                    }
                } else if i + 2 < b.len() && b[i + 2] == b'\'' {
                    i += 2;
                }
            }
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// `s` with every inline test module removed; the code before AND AFTER it stays. An unbalanced module is a loud failure, never a silent cut.
fn without_inline_test_modules(text: &str) -> String {
    // a `#[cfg(test)]` at the very START of the text counts too (a virtual newline in front: the marker is start-of-text or after a newline)
    let owned = format!("\n{text}");
    let s = owned.as_str();
    let marker = "\n#[cfg(test)]\n";
    let mut out = String::new();
    let mut from = 0;
    while let Some(i) = s[from..].find(marker) {
        let at = from + i;
        let after = at + marker.len();
        let line = s[after..].lines().next().unwrap_or("");
        if line.starts_with("mod ") && line.trim_end().ends_with('{') {
            out.push_str(&s[from..at]);
            let open = after + line.trim_end().len() - 1;
            let end = matching_brace(s, open).unwrap_or_else(|| panic!("an inline test module near byte {at} has no matching closing brace"));
            from = end + 1;
        } else {
            out.push_str(&s[from..after]);
            from = after;
        }
    }
    out.push_str(&s[from..]);
    out.strip_prefix('\n').map(str::to_string).unwrap_or(out)
}

fn all_sources() -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/src");
    // read every file once, then drop the module files that are test-only: a file named by a `#[cfg(test)]` + `mod NAME;` declaration in ANY source file holds test code, not kernel code
    let mut files: Vec<(String, String)> = Vec::new();
    let mut stack = vec![std::path::PathBuf::from(dir)];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).expect("src dir").flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "rs") {
                let rel = p.strip_prefix(dir).expect("under src").to_string_lossy().replace('\\', "/");
                files.push((rel.clone(), std::fs::read_to_string(&p).expect("source")));
            }
        }
    }
    let mut test_only: Vec<String> = Vec::new();
    for (_, s) in &files {
        for r in s.split("#[cfg(test)]\nmod ").skip(1) {
            if let Some(n) = r.split(|c| c == ';' || c == ' ').next() {
                if r[n.len()..].starts_with(';') {
                    test_only.push(n.to_string());
                }
            }
        }
    }
    files
        .into_iter()
        .filter(|(rel, _)| !test_only.iter().any(|n| rel.rsplit('/').next() == Some(&format!("{n}.rs"))))
        .map(|(rel, _)| {
            let src = non_test_source(&rel);
            (rel, src)
        })
        .collect()
}

/// **EVERY TASK ROW IS INSERTED THROUGH `insert_task`, WHICH RESERVES AT BIRTH.** The table's insert is called from `insert_task` only (twice: its two `cfg` variants), and `insert_task` calls `task_birth`
/// before it. A planted extra insert path (or one that skips the reservation) is caught by name.
#[test]
fn every_task_creation_path_reserves_its_epoch_slot_at_birth() {
    let mut inserts: Vec<(String, usize)> = Vec::new();
    for (name, src) in all_sources() {
        let n = src.matches("tasks.insert(").count();
        if n > 0 {
            inserts.push((name, n));
        }
    }
    assert_eq!(inserts, vec![("lib.rs".to_string(), 2)], "tasks.insert( appears only in lib.rs insert_task (two cfg variants): {inserts:?}");
    let lib = non_test_source("lib.rs");
    let body_start = lib.find("fn insert_task(").expect("insert_task");
    let body = &lib[body_start..];
    let birth = body.find("self.task_birth(id)").expect("insert_task reserves at birth");
    let insert = body.find("tasks.insert(").expect("and inserts");
    assert!(birth < insert, "the reservation comes BEFORE the row exists");
    // the checker convicts the shape that skips it
    assert!(body.replacen("self.task_birth(id)", "true", 1).find("self.task_birth(id)").is_none());
}

/// **EVERY ID SOURCE IS A MONOTONE COUNTER THAT REFUSES ON EXHAUSTION.** The id counters (struct fields named `next_*` / `last_*` holding a `u64`) are exactly the known ones, and every assignment to each
/// advances it with `saturating_add` / `checked_add` (never a wrap, never a reset to a lower value). A new counter, or a counter advanced any other way, fails here until it is listed with its check.
/// Kinds and their id sources: Task/Endpoint over a task: `next_id`; Memory/objects: the creation sequence in the id (`next_frame`, `next_untyped`; past its field `id_for` yields none and the creation is
/// refused); CNode `next_cnode`, share `next_share`, EPT `next_ept`, guest table `next_table`, VCPU `next_vcpu` (all saturating); IRQ handler generation `next_gen` (checked, refuses when exhausted); badged endpoint: `last_badged`; scheduling context: `next_sc`; Notification: `last_notif`; signal slot: `last_signal`; reply: `last_reply`; Device/special: fixed constants (never created).
#[test]
fn every_id_source_is_monotone_and_refuses_on_exhaustion() {
    let known = ["last_badged", "last_notif", "last_reply", "last_signal", "next_cnode", "next_ept", "next_frame", "next_gen", "next_id", "next_sc", "next_share", "next_table", "next_untyped", "next_vcpu"];
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut bad: Vec<String> = Vec::new();
    for (file, src) in all_sources() {
        for line in src.lines() {
            let t = line.trim();
            // a field declaration `name: u64,`
            for pre in ["next_", "last_"] {
                if let Some(rest) = t.strip_prefix(pre) {
                    if let Some(end) = rest.find(": u64") {
                        let name = format!("{pre}{}", &rest[..end]);
                        if name.chars().all(|c| c.is_ascii_lowercase() || c == '_') {
                            seen.insert(name);
                        }
                    }
                }
            }
            // an assignment to a known counter must advance it by saturating/checked add (or be its initial value)
            for c in known {
                if let Some(pos) = t.find(&format!(".{c} = ")) {
                    let rhs = &t[pos + c.len() + 4..];
                    // `next_gen` (IRQ handler generation, irqctl.rs irq_issue) is assigned the value of a `checked_add` taken two lines above (`let Some(g) = ...checked_add(1) else { return Err }`): an exhausted counter REFUSES
                    let ok = rhs.contains("saturating_add(") || rhs.contains("checked_add(") || rhs.starts_with("seq") || (c == "next_gen" && file == "irqctl.rs" && rhs == "g;")
                        // `last_notif` (ipcx.rs create_notification_inner) is assigned `next`, taken from `last_notif.saturating_add(1)` on the line above, after the epoch slot was reserved
                        || (c == "last_notif" && file == "ipcx.rs" && rhs == "next;");
                    if !ok {
                        bad.push(format!("{file}: {t}"));
                    }
                }
            }
        }
    }
    let seen: Vec<&str> = seen.iter().map(String::as_str).filter(|n| known.contains(n) || n.starts_with("next_") || n.starts_with("last_")).collect();
    let unknown: Vec<&&str> = seen.iter().filter(|n| !known.contains(n)).collect();
    assert!(unknown.is_empty(), "NEW id counters {unknown:?} are not in the census: list each with its monotone-and-refuse check");
    assert!(bad.is_empty(), "an id counter is advanced other than by saturating/checked add: {bad:?}");
}

/// **THE SEALED GATE REFUSES A STALE CAPABILITY, explicitly (the door the first version of this unit missed).** Send, receive and exit through `syscall_sealed` with the capabilities of a dead task whose id
/// has been reused: each is `Denied` by the gate before any dispatch, and the new task is untouched.
/// Planted fault `plant_verify_dead_without_liveness` together with `plant_task_birth_no_reserve` (the sealed gate through the epoch table alone) -> RED.
#[test]
fn the_sealed_syscall_gate_refuses_a_stale_capability_on_send_receive_and_exit() {
    let mut k = kernel(5);
    let (t, peer) = (k.spawn(), k.spawn());
    let (w, r, x) = (k.sealed_endpoint_cap(t, Rights::WRITE), k.sealed_endpoint_cap(t, Rights::READ), k.sealed_task_cap(t, Rights::EMPTY));
    k.retire_task(t);
    k.next_id = t;
    let t2 = k.spawn();
    assert_eq!(t2, t);
    assert_eq!(k.syscall_sealed(peer, SealedRequest { call: Syscall::Send, cap: w, args: [1, 0, 0, 0] }), SysResult::Denied, "send");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Recv, cap: r, args: [0; 4] }), SysResult::Denied, "receive");
    assert_eq!(k.syscall_sealed(t2, SealedRequest { call: Syscall::Exit, cap: x, args: [0; 4] }), SysResult::Denied, "exit");
    assert!(k.tasks.contains_key(&t2) && k.inbox_snapshot(t2).is_some_and(|v| v.is_empty()), "the new task is untouched: alive, nothing queued");
}

// ================================ NO BYPASS (structural) ================================

/// Every way kernel or gate code can ask "does this capability verify": the patterns, and where each is allowed with the reason. ANYTHING ELSE fails by name. A new door must go through `Kernel::cap_verify`
/// (or the `LiveVerifier` that wraps it for `authorize_sealed`).
const VERIFY_PATTERNS: [(&str, &[(&str, &str)]); 7] = [
    ("cap_authority.verify(", &[]),
    ("authority().verify", &[]),
    ("authority()", &[]),
    ("authorize_sealed(", &[("lib.rs", "syscall_sealed, called with `&LiveVerifier(self)`")]),
    (".verify_cap(", &[("epochs.rs", "the trait impl that forwards to the table's own check; reached only through LiveVerifier / cap_verify"), ("lib.rs", "LiveVerifier::verify_cap, which calls cap_verify")]),
    ("cap_authority.status(", &[("lib.rs", "cap_verify itself: the one place `Dead` is accepted, and only when nothing lives at the id")]),
    ("CapAuthority::verify", &[]),
];

fn code_lines(src: &str) -> Vec<(usize, String)> {
    src.lines().enumerate().filter(|(_, l)| !l.trim_start().starts_with("//")).map(|(i, l)| (i + 1, l.to_string())).collect()
}

fn bypasses(sources: &[(String, String)]) -> Vec<String> {
    let mut bad = Vec::new();
    for (file, src) in sources {
        for (n, line) in code_lines(src) {
            for (pat, allowed) in VERIFY_PATTERNS {
                if line.contains(pat) && !allowed.iter().any(|(f, _)| f == file) {
                    bad.push(format!("{file}:{n}: `{pat}` is not an allowed verify path: {}", line.trim()));
                }
            }
        }
    }
    bad
}

/// **NO KERNEL OR GATE CODE VERIFIES A CAPABILITY EXCEPT THROUGH THE LIVENESS NET.** Every direct use of the epoch table's verdict is listed with its reason; any other fails by name. In `lib.rs`, the one
/// `authorize_sealed(` call is given the `LiveVerifier`, and `LiveVerifier` delegates to `cap_verify`. Checker convicted on the planted shapes below.
#[test]
fn no_kernel_or_gate_code_path_verifies_a_capability_except_through_the_liveness_net() {
    let sources = all_sources();
    let bad = bypasses(&sources);
    assert!(bad.is_empty(), "a capability is verified outside the liveness net: {bad:#?}");
    let lib = &sources.iter().find(|(f, _)| f == "lib.rs").expect("lib.rs").1;
    let call = lib.lines().find(|l| l.contains("authorize_sealed(") && !l.trim_start().starts_with("//")).expect("the sealed gate");
    assert!(call.contains("LiveVerifier("), "the sealed gate must verify through LiveVerifier: {call}");
    let live = lib.find("impl synthyrion_capauth::CapVerifier for LiveVerifier").expect("LiveVerifier");
    assert!(lib[live..].lines().take(6).any(|l| l.contains("self.0.cap_verify(cap)")), "LiveVerifier delegates to cap_verify");
    // the checker convicts a direct verify added to a gate file, and a sealed gate handed the bare table
    let mut planted = sources.clone();
    if let Some(g) = planted.iter_mut().find(|(f, _)| f == "gate.rs") {
        g.1.push_str("
fn x(&self, c: &SealedCap) -> bool { self.cap_authority.verify(c) }\n");
    }
    assert!(!bypasses(&planted).is_empty(), "a direct verify in gate.rs is caught");
    let mut planted2 = sources.clone();
    if let Some(l) = planted2.iter_mut().find(|(f, _)| f == "ipcx.rs") {
        l.1.push_str("
fn y(&self) { let _ = synthyrion_abi::authorize_sealed(self.authority(), &req); }\n");
    }
    assert!(!bypasses(&planted2).is_empty(), "an authorize_sealed outside lib.rs is caught");
}

/// **A NEW NOTIFICATION HAS ITS EPOCH SLOT BEFORE ANY CAPABILITY EXISTS.** `create_notification` reserves the slot in the creating call: the table grows by one, with no `sealed_wait_cap` minted. A table that cannot
/// give the slot REFUSES the creation (id 0, counted `Limit::EpochSlots`) and the id counter does not move. Planted fault `plant_notification_birth_no_reserve` -> RED.
#[test]
fn a_new_notification_has_its_epoch_slot_before_any_capability_exists() {
    let mut k = kernel(8);
    let before = k.epoch_slots();
    let n = k.create_notification();
    assert_ne!(n, 0, "a notification was made");
    assert_eq!(k.epoch_slots(), before + 1, "its slot was reserved at creation, before any mint");
    let mut id = 1u64 << 50;
    while k.cap_authority.reserve_object(synthyrion_caps::ObjKind::Memory, id) {
        id += 1;
    }
    assert_eq!(k.create_notification(), 0, "a full table refuses the creation");
    assert_eq!(k.limit_refusals(Limit::EpochSlots), 1, "counted by name");
}

// ================================ MEMORY AND NOTIFICATION CREATION PATHS (structural) ================================

/// The places a kernel Memory object or a notification is FILED, each with the text its own body must contain: the reservation (or the mint, which reserves) INSIDE the creating call, before it returns. A new
/// filing site that is not listed fails by name; a listed one whose body lost its reservation fails by name.
const CREATION_SITES: [(&str, &str, &str, &str); 4] = [
    ("objects.rs", "create_root_untyped", "objs.insert_at(", "cap_authority.mint(ObjKind::Memory"),
    ("objects.rs", "create_device_untyped", "objs.insert_at(", "cap_authority.mint(ObjKind::Memory"),
    ("objects.rs", "retype_in_for", "objs.insert_at(", "cap_authority.reserve_object(ObjKind::Memory"),
    ("ipcx.rs", "create_notification_inner", "notifs.insert(", "cap_authority.reserve_object(ObjKind::Notification"),
];

/// The body of the method `name` in `src`: from its `fn` line to the next method at the same indentation (or the end).
fn fn_body_text<'a>(src: &'a str, name: &str) -> Option<&'a str> {
    let start = src.find(&format!("fn {name}("))?;
    let rest = &src[start..];
    let end = ["\n    fn ", "\n    pub fn ", "\n    pub(crate) fn "].iter().filter_map(|m| rest[1..].find(m)).min().map_or(rest.len(), |e| e + 1);
    Some(&rest[..end])
}

fn creation_problems(sources: &[(String, String)]) -> Vec<String> {
    let mut bad = Vec::new();
    for (file, src) in sources {
        for marker in ["objs.insert_at(", "notifs.insert("] {
            let mut from = 0;
            while let Some(i) = src[from..].find(marker) {
                let at = from + i;
                from = at + marker.len();
                if src[..at].lines().last().is_some_and(|l| l.trim_start().starts_with("//")) {
                    continue;
                }
                // the method this call sits in
                let Some(fs) = src[..at].rfind("fn ") else { continue };
                let name: String = src[fs + 3..].chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                match CREATION_SITES.iter().find(|(f, n, m, _)| f == file && *n == name && *m == marker) {
                    None => bad.push(format!("{file}: `{name}` files an object with `{marker}` and is not in the creation census")),
                    Some((_, n, _, need)) => {
                        if !fn_body_text(src, n).is_some_and(|b| b.contains(need)) {
                            bad.push(format!("{file}: `{name}` files an object but its body no longer contains `{need}`"));
                        }
                    }
                }
            }
        }
    }
    bad
}

/// **EVERY MEMORY AND NOTIFICATION CREATION PATH RESERVES ITS EPOCH SLOT INSIDE THE CREATING CALL, BEFORE IT RETURNS** (so the liveness net does not need to cover those kinds: a stale capability of theirs reads
/// `Revoked`). The sites are listed with their required reservation; a new filing site, or a listed one without its reservation, fails by name; the checker is convicted on both planted shapes.
#[test]
fn every_memory_and_notification_creation_path_reserves_its_slot_in_the_creating_call() {
    let sources = all_sources();
    let bad = creation_problems(&sources);
    assert!(bad.is_empty(), "a Memory or Notification creation path does not reserve its slot at creation: {bad:#?}");
    // every listed site really exists (a rename must not silently empty the census)
    for (file, name, marker, _) in CREATION_SITES {
        let src = &sources.iter().find(|(f, _)| f == file).expect("file").1;
        assert!(fn_body_text(src, name).is_some_and(|b| b.contains(marker)), "{file}: `{name}` no longer files with `{marker}`: update the census");
    }
    // planted shape 1: a new creation path that files an object and returns without reserving
    let mut planted = sources.clone();
    if let Some(o) = planted.iter_mut().find(|(f, _)| f == "objects.rs") {
        o.1.push_str("\n    fn plant_new_object(&mut self) {\n        self.o.objs.insert_at(a, b, c, d);\n    }\n");
    }
    assert!(creation_problems(&planted).iter().any(|p| p.contains("plant_new_object")), "an unlisted creation path is caught by name");
    // planted shape 2: a listed path whose reservation was removed
    let mut planted2 = sources.clone();
    if let Some(i) = planted2.iter_mut().find(|(f, _)| f == "ipcx.rs") {
        i.1 = i.1.replacen("cap_authority.reserve_object(ObjKind::Notification", "cap_authority.mint_nothing(ObjKind::Notification", 1);
    }
    assert!(creation_problems(&planted2).iter().any(|p| p.contains("create_notification_inner")), "a path that lost its reservation is caught by name");
}

/// **THE SCANNER KEEPS THE CODE AFTER A TEST MODULE.** The source scans of this file (verify paths, task creation, id counters, creation sites) once cut each file at its first inline test module, which hid
/// any non-test code below it. They now remove only the module's own brace-balanced span (string and char literals containing braces included). A bypass placed BELOW a test module is refused.
#[test]
fn the_source_scanner_keeps_scanning_after_an_inline_test_module() {
    let src = "fn a() {}\n#[cfg(test)]\nmod t {\n    fn x() { let _s = \"}\"; let _c = '{'; let _d = '}'; }\n}\nfn after() { let _ = 1; }\n";
    let kept = without_inline_test_modules(src);
    assert!(kept.contains("fn a()") && kept.contains("fn after()"), "code before and after the module stays");
    assert!(!kept.contains("fn x()"), "the module itself is removed");
    let text = "fn pre() {}\n#[cfg(test)]\nmod early_tests {\n    fn t() { let _s = \"{\"; }\n}\nfn below(&self, c: &SealedCap) -> bool { self.cap_authority.verify(c) }\n";
    let found = bypasses(&[("gate.rs".to_string(), without_inline_test_modules(text))]);
    assert!(found.iter().any(|f| f.contains("gate.rs")), "a direct verify BELOW a test module is refused: {found:?}");
    // and the same text inside the module is not
    // (this case has the marker at position 0 of the text on purpose: start-of-text counts)
    let inside = "#[cfg(test)]\nmod early_tests {\n    fn t(&self, c: &SealedCap) -> bool { self.cap_authority.verify(c) }\n}\n";
    assert!(bypasses(&[("gate.rs".to_string(), without_inline_test_modules(inside))]).is_empty(), "inside a test module it is allowed");
}
