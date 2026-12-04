// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
// A `tests/` target is its OWN crate root: the `#![forbid(unsafe_code)]` in `src/lib.rs` is an
// INNER attribute and reaches none of it.
#![forbid(unsafe_code)]

//! **The LTP syscall map — what the Linux Test Project exercises, and what of it could ever reach us.**
//!
//! Corpus: **LTP (github.com/linux-test-project/ltp), `GPL-2.0-or-later`** (`COPYING`, and
//! `README.rst` line 1 carries `SPDX-License-Identifier: GPL-2.0-or-later`). **NOT VENDORED, NOT
//! PORTED, NOT READ FOR EXPRESSION.** It lives at `<local>\_corpora\ltp`. Under the standing rule
//! that a rewrite implements from FACTS and never re-emits foreign source, what is taken from LTP
//! here is a **list of syscall names it has directories for** — a fact about coverage, not
//! expression. No LTP code is reproduced, adapted or translated anywhere in this tree.
//!
//! # ⚠ THE MAP IS THE DELIVERABLE, AND IT IS MOSTLY EMPTY BY DESIGN
//!
//! LTP measured, 2026-08-24, at `--depth 1` of `main`:
//!
//! | population | count |
//! |---|---|
//! | `testcases/kernel/syscalls/` directories (one per syscall) | **384** |
//! | test `.c` files under those directories | **1,396** |
//! | Open POSIX Test Suite conformance interfaces | **191** |
//! | Open POSIX conformance test `.c` files | **1,876** |
//! | all `.c` under `testcases/` | **4,231** |
//! | `runtest/` suite files | **66** |
//!
//! **SYNTHYRION OS implements SEVEN syscalls.** [`Syscall`] is a closed enum and
//! `microkernel::Kernel::dispatch` has exactly seven arms. There is **no libc, no POSIX layer and
//! no crate providing one** — `crates/` holds nothing named libc/posix/musl/newlib.
//!
//! So the intersection is not "small", it is **structural**. SYNTHYRION is a capability microkernel: a
//! syscall takes a `Cap` naming an object and the rights asked of it. A POSIX syscall takes a file
//! descriptor, a pointer and an errno contract. **Those are different ABIs, not different spellings
//! of one ABI**, and that is why the table below records *nearest analogue* and never *equivalent*.
//!
//! # THE MAP
//!
//! | SYNTHYRION syscall | nearest LTP directory | LTP test files there | can LTP's tests run against ours? |
//! |---|---|---|---|
//! | `Yield` | `sched_yield` | 1 | shape matches; no ELF loader or libc to host the binary |
//! | `MapMemory` | `mmap` | 21 | **no** — `mmap(2)` takes addr/len/prot/flags/fd/off; ours takes a memory `Cap` |
//! | `Unmap` | `munmap` | 3 | **no** — same reason |
//! | `Exit` | `exit_group` (1), `exit` (2) | 3 | shape matches; no process model LTP's harness assumes |
//! | `Send` | `sendmsg` (3), `sendto` (3) | 6 | **no** — ours is endpoint-cap IPC, not a socket |
//! | `Recv` | `recvmsg` (3), `recvfrom` (1) | 4 | **no** — same reason |
//! | `VaultOp` | `keyctl` (9), `add_key` (5) | 14 | **no** — Linux keyring exposes key material paths; `VaultOp` never extracts a key |
//!
//! **Nearest-analogue LTP test files reachable at all: 52 of 1,396 = 3.7%.** Of SYNTHYRION's seven
//! syscalls, **four** (`Yield`, `MapMemory`, `Unmap`, `Exit`) have a same-shaped POSIX counterpart
//! and **three** (`Send`, `Recv`, `VaultOp`) have none — their POSIX neighbours differ in what the
//! call is *about*, not merely in argument order.
//!
//! **UNIMPLEMENTED: 377 of LTP's 384 syscall directories name a syscall SYNTHYRION has no arm for** —
//! `open`, `read`, `write`, `fork`, `execve`, `stat`, `ioctl`, `poll`, `futex`, `ptrace` and 367
//! more. That number is the deliverable the brief asked for and it is worth more than a green run:
//! it is the size of the POSIX surface SYNTHYRION would have to grow before LTP is a test suite rather
//! than a wishlist — **and growing it is a decision, not an oversight.** A capability kernel that
//! implemented `open`/`read`/`write` on descriptors would have abandoned the property the seven
//! syscalls exist to have.
//!
//! # WHAT THIS TEST ACTUALLY CHECKS
//!
//! The prose above goes stale the moment somebody adds an eighth syscall. So the seven are pinned
//! here: **add or remove a `Syscall` variant and this test goes RED**, naming the map as the thing
//! that must be re-derived. That is the difference between a map and a comment.

use synthyrion_abi::{required_rights, Syscall};

/// The syscall surface this map was derived against, and the LTP directory each was mapped to.
///
/// `None` means **no LTP directory names anything with this call's meaning** — recorded as a fact,
/// because "we did not look" and "we looked and there is nothing" are different answers.
const MAPPED_SURFACE: &[(Syscall, Option<&str>)] = &[
    (Syscall::Yield, Some("sched_yield")),
    (Syscall::Send, Some("sendmsg")),
    (Syscall::Recv, Some("recvmsg")),
    (Syscall::MapMemory, Some("mmap")),
    (Syscall::Unmap, Some("munmap")),
    (Syscall::VaultOp, Some("keyctl")),
    (Syscall::Exit, Some("exit_group")),
];

/// LTP's own totals on the checkout this map was derived from, so a later reader can tell whether
/// the corpus moved under the map.
const LTP_SYSCALL_DIRS: usize = 384;
const LTP_SYSCALL_TEST_FILES: usize = 1_396;
const LTP_NEAREST_ANALOGUE_TEST_FILES: usize = 52;

#[test]
fn the_syscall_surface_the_ltp_map_was_derived_against_has_not_moved() {
    // An exhaustive `match` is the pin. A new variant makes this fail to COMPILE, which is stronger
    // than any assertion: the map cannot silently describe a surface that no longer exists.
    for (call, _) in MAPPED_SURFACE {
        match call {
            Syscall::Yield
            | Syscall::Send
            | Syscall::Recv
            | Syscall::MapMemory
            | Syscall::Unmap
            | Syscall::VaultOp
            | Syscall::Exit => {}
        }
    }

    assert_eq!(
        MAPPED_SURFACE.len(),
        7,
        "the LTP map was derived against a 7-syscall surface; re-derive it before changing this"
    );

    // Every mapped call must still be a call the authority gate knows how to price. A syscall with
    // no rights requirement would be one the map describes and the kernel does not gate.
    for (call, _) in MAPPED_SURFACE {
        // `Rights` lives in `synthyrion_caps` and is not re-exported here, so "is this the empty set" is
        // asked by comparing against a call the ABI defines as requiring nothing. That avoids a
        // dev-dependency on a second crate purely to name a constant.
        let empty = required_rights(Syscall::Yield);
        let expected_empty = matches!(call, Syscall::Yield | Syscall::Exit);
        assert_eq!(
            required_rights(*call) == empty,
            expected_empty,
            "{call:?} changed its rights requirement — the map's `can LTP run against ours` column \
             is derived from what each call is ABOUT, so it must be re-read"
        );
    }
}

#[test]
fn the_unimplemented_share_is_stated_as_a_number_and_not_as_the_word_most() {
    let implemented = MAPPED_SURFACE.len();
    let unimplemented = LTP_SYSCALL_DIRS - implemented;
    assert_eq!(unimplemented, 377);

    // The ratio is printed rather than asserted-away, because it is the finding.
    println!("LTP syscall directories                     : {LTP_SYSCALL_DIRS}");
    println!("  SYNTHYRION has an arm for                       : {implemented}");
    println!("  SYNTHYRION has NO arm for                       : {unimplemented}");
    println!("LTP syscall test .c files                   : {LTP_SYSCALL_TEST_FILES}");
    println!("  under a nearest-analogue directory        : {LTP_NEAREST_ANALOGUE_TEST_FILES}");
    println!(
        "  share reachable even in principle         : {:.1}%",
        100.0 * LTP_NEAREST_ANALOGUE_TEST_FILES as f64 / LTP_SYSCALL_TEST_FILES as f64
    );
    println!(
        "  ⚠ 'reachable in principle' is NOT 'runnable'. There is no libc, no ELF loader and no \
         POSIX process model in this tree, and 3 of the 7 calls (Send/Recv/VaultOp) have no POSIX \
         counterpart that means the same thing."
    );
}
