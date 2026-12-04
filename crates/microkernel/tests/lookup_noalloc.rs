// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE SYSCALL PATH OF A SLOT LOOKUP ALLOCATES NOTHING** (ruling CNODE-LOOKUP-NOALLOC-1; review of F29's census). `cnode_lookup` (gate selector 67) answers a slot's kind, object, rights and badge;
//! it used to build the slot's whole `SlotView` first, whose `children` is a `Vec` (a heap allocation per child plus the Vec), so a system call touched the kernel heap. The tests count the
//! kernel's heap allocations with the workspace's counting allocator while a gate call looks up a capability that HAS CHILDREN, and require ZERO.
//! Planted fault `plant_gate_lookup_allocates` (the gate arm builds the allocating view again) -> RED.
#![forbid(unsafe_code)]
#![allow(deprecated)]

use synthyrion_caps::Rights;
use microkernel::gate_st as st;
use microkernel::{BootDevice, GateCall, Kernel, RetypeKind, UserMem, SLOT_FIRST_UNTYPED, SLOT_ROOT_CNODE};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

/// A caller's memory that takes any aligned 8-byte write.
struct Mem(Vec<u64>);
impl UserMem for Mem {
    fn read(&self, _: u64, _: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        if data.len() % 8 != 0 || addr % 8 != 0 {
            return false;
        }
        let first = (addr / 8) as usize;
        if first + data.len() / 8 > self.0.len() {
            return false;
        }
        for (k, chunk) in data.chunks_exact(8).enumerate() {
            self.0[first + k] = u64::from_le_bytes(chunk.try_into().unwrap_or([0; 8]));
        }
        true
    }
}

const D: u8 = 6;

/// A booted kernel whose root holds an untyped capability with `kids` Frame capabilities derived from it.
fn world(kids: usize) -> (Kernel, u64) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.lookup.noalloc1synt.microkernel.lookup.noalloc1");
    let rt = k.boot_root_task(&[512usize], &[BootDevice { object: 0x3F8, rights: Rights::READ.union(Rights::WRITE) }], D).expect("boot");
    k.set_task_cspace(&rt.schedule, rt.info.root_task, &rt.cnode).expect("root cspace");
    let t = rt.info.root_task;
    let at = rt.info.first_free;
    if kids > 0 {
        assert_eq!(k.cs_retype(t, (SLOT_FIRST_UNTYPED as u64, D), RetypeKind::Frame, kids, (SLOT_ROOT_CNODE as u64, D), at), Ok(()));
    }
    (k, t)
}

/// Gate selector 67 on a capability with children: the status and the heap.
fn gate_lookup(k: &mut Kernel, t: u64) -> (u64, u64) {
    let mut mem = Mem(vec![0; 16]);
    let (r, c) = synthyrion_testalloc::measure(|| k.kernel_gate(t, GateCall { selector: 67, cptr: SLOT_FIRST_UNTYPED as u64, depth: u64::from(D), args: [0, 0, 0, 0] }, &mut mem));
    assert_eq!(r.status, st::OK, "the lookup answered");
    assert_eq!(mem.0[0], 0, "the slot is occupied (word 0 of the record is 0 = full)");
    (c.allocs, c.bytes_allocated)
}

/// **Selector 67 on a capability with 8 children allocates nothing** (and neither does one with none).
#[test]
fn the_cnode_lookup_gate_call_allocates_nothing_even_for_a_capability_with_children() {
    let (mut k, t) = world(8);
    let _warm = gate_lookup(&mut k, t); // the first call may touch lazily built state of the test kernel; the second is the measurement
    let (allocs, bytes) = gate_lookup(&mut k, t);
    assert_eq!((allocs, bytes), (0, 0), "a cnode_lookup system call must not touch the kernel heap");
    let (mut k0, t0) = world(0);
    let _ = gate_lookup(&mut k0, t0);
    assert_eq!(gate_lookup(&mut k0, t0), (0, 0));
}

/// **`cs_lookup_into` / `cnode_lookup_into` answer exactly what the allocating view answers, into a caller's buffer, with explicit truncation, and allocate nothing.** A capability with 8 children:
/// a buffer of 8 holds them all in the view's order (oldest first) and says `truncated == false`; a buffer of 3 holds the first 3 and says `truncated`; an empty buffer reports the head and `truncated`;
/// a capability with no children reports `children == 0` and not truncated; every call is measured at zero allocations.
#[test]
fn the_buffered_lookup_equals_the_view_truncates_explicitly_and_allocates_nothing() {
    let (k, t) = world(8);
    let want = k.cs_lookup(t, SLOT_FIRST_UNTYPED as u64, D).expect("lookup").expect("occupied");
    assert_eq!(want.children.len(), 8);
    let mut full = [(0u64, 0usize); 8];
    let (h, c) = synthyrion_testalloc::measure(|| k.cs_lookup_into(t, SLOT_FIRST_UNTYPED as u64, D, &mut full));
    let h = h.expect("lookup").expect("occupied");
    assert_eq!((c.allocs, c.bytes_allocated), (0, 0), "the buffered lookup allocates nothing");
    assert_eq!((h.kind, h.object, h.rights, h.badge, h.parent), (want.kind, want.object, want.rights, want.badge, want.parent));
    assert_eq!((h.children, h.truncated), (8, false));
    assert_eq!(&full[..], &want.children[..], "the children, oldest first, as the view lists them");
    let mut three = [(0u64, 0usize); 3];
    let h3 = k.cs_lookup_into(t, SLOT_FIRST_UNTYPED as u64, D, &mut three).expect("lookup").expect("occupied");
    assert_eq!((h3.children, h3.truncated), (3, true), "a short buffer holds the first 3 and SAYS there were more");
    assert_eq!(&three[..], &want.children[..3]);
    let h0 = k.cs_lookup_head(t, SLOT_FIRST_UNTYPED as u64, D).expect("lookup").expect("occupied");
    assert_eq!((h0.children, h0.truncated, h0.kind, h0.object), (0, true, want.kind, want.object));
    // a capability with no children
    let (k0, t0) = world(0);
    let mut buf = [(0u64, 0usize); 4];
    let e = k0.cs_lookup_into(t0, SLOT_FIRST_UNTYPED as u64, D, &mut buf).expect("lookup").expect("occupied");
    assert_eq!((e.children, e.truncated), (0, false));
    // an empty slot
    assert_eq!(k0.cs_lookup_into(t0, 40, D, &mut buf), Ok(None));
}

/// **No system-call path reaches the allocating view** (mechanical check): the gate dispatcher's source never names `cs_lookup(`, `cnode_lookup(`, `cnode_dump(`, `.view(` or `kids_of(`. (The behavioural
/// proof is the zero-heap test above; this one convicts a future arm that calls them, whatever the arm does with the result.) The planted fault is `plant_gate_lookup_allocates`, which keeps the
/// call under a `cfg` attribute: the scan reads the source with every line that follows a `plant_` cfg attribute removed, so a shipped (uncfg'd) call is what it finds.
#[test]
fn no_gate_arm_names_the_allocating_lookup_functions() {
    let src = include_str!("../src/gate.rs");
    let mut kept = Vec::new();
    let mut skip_next = false;
    for line in src.lines() {
        if skip_next {
            skip_next = false;
            continue;
        }
        if line.trim_start().starts_with("#[cfg(feature = \"plant_") {
            skip_next = true;
            continue;
        }
        let code = line.split("//").next().unwrap_or("");
        kept.push(code.to_string());
    }
    let text = kept.join("\n");
    for banned in ["cs_lookup(", "cnode_lookup(", "cnode_dump(", ".view(", "kids_of("] {
        assert!(!text.contains(banned), "gate.rs names `{banned}`: a system-call path would allocate (CNODE-LOOKUP-NOALLOC-1)");
    }
}

/// The number of descendants of a slot by the allocating view (the oracle): a walk of `SlotView::children` through `cs_lookup`.
fn oracle(k: &Kernel, t: u64, cptr: u64) -> usize {
    let v = k.cs_lookup(t, cptr, D).expect("lookup").expect("occupied");
    v.children.iter().map(|&(_, slot)| 1 + oracle(k, t, slot as u64)).sum()
}

/// **The count of descendants a revoke step reports allocates nothing and equals the allocating oracle** (CNODE-LOOKUP-NOALLOC-1: `revoke_ids` counted with a `Vec` stack on a system-call path): a tree
/// of Frame capabilities (8 children of the untyped, each copied once more, 16 descendants in two levels, plus one deeper chain), every slot's count is measured at ZERO heap allocations and
/// equals the oracle. Planted fault `plant_descendants_count_allocates` (the count builds the Vec stack again) -> RED on the heap assertion.
#[test]
fn the_revoke_descendant_count_allocates_nothing_and_equals_the_oracle() {
    let (mut k, t) = world(8);
    let first_free = k.cs_lookup(t, SLOT_FIRST_UNTYPED as u64, D).expect("lookup").expect("occupied").children;
    assert_eq!(first_free.len(), 8);
    // copy each frame capability once more, into free slots after the frames
    let free_from = first_free.iter().map(|c| c.1).max().unwrap() + 1;
    for (n, &(_, slot)) in first_free.iter().enumerate() {
        assert_eq!(k.cs_copy(t, ((free_from + n) as u64, D), (slot as u64, D), Rights::ALL), Ok(()));
    }
    for cptr in std::iter::once(SLOT_FIRST_UNTYPED as u64).chain(first_free.iter().map(|c| c.1 as u64)) {
        let want = oracle(&k, t, cptr);
        let (got, c) = synthyrion_testalloc::measure(|| k.revoke_remaining_for_test(t, cptr, D));
        assert_eq!(got, Some(want), "descendants of slot {cptr}");
        assert_eq!((c.allocs, c.bytes_allocated), (0, 0), "the count for slot {cptr} touched the heap");
    }
    assert_eq!(oracle(&k, t, SLOT_FIRST_UNTYPED as u64), 16, "the untyped has 8 children and 8 copies below them");
}

/// **The revoke step's counting code names no allocating walk** (mechanical check, CNODE-LOOKUP-NOALLOC-1): the source of `revoke_ids` (from its `fn` line to the next doc comment) contains neither
/// `kids_of(` nor `Vec`, and `descendants_walk`'s shipped body (with the plant branch removed) neither.
#[test]
fn the_revoke_step_names_no_allocating_walk() {
    let src = include_str!("../src/cspace.rs");
    let body = |from: &str, to: &str| {
        let a = src.find(from).expect(from);
        let b = src[a..].find(to).map(|i| a + i).expect(to);
        src[a..b]
            .lines()
            .map(|l| l.split("//").next().unwrap_or("").to_string())
            .collect::<Vec<_>>()
            .join("\n")
    };
    let revoke = body("fn revoke_ids(", "/// Look at a slot (needs READ on the CNode)");
    assert!(!revoke.contains("kids_of(") && !revoke.contains("Vec"), "revoke_ids names an allocating walk");
    let count = body("pub(crate) fn descendants_walk(", "/// The count with the shipped bound.");
    let shipped = count.split("return (left, true);\n        }").nth(1).expect("the shipped body follows the plant branch");
    assert!(!shipped.contains("kids_of(") && !shipped.contains("Vec") && !shipped.contains("push("), "descendants_walk's shipped body names an allocating walk");
}

/// **A count cut short says so: `(n, incomplete)`, never a silently short `(n, complete)`** (the bound at its edge): on a tree of 16 descendants the walk needs a known number of steps; with every limit
/// below that number the answer is `complete == false` and the count never exceeds the truth, with the needed number (the bound exactly) it is `(16, true)`, and with one step fewer than needed (the
/// tree is one past the bound) it is incomplete again. A revoke built on it reports `More`, never `Done`, for an incomplete count. (The shipped bound `2 * WALK_MAX + 2` cannot be reached by a
/// well-formed tree: at most MAX_CAP_NODES records exist and the walk takes at most two steps per descendant.) Planted fault `plant_descendants_incomplete_dropped` -> RED.
#[test]
fn a_descendant_count_cut_short_reports_incomplete_and_never_a_short_complete_count() {
    let (mut k, t) = world(8);
    let kids = k.cs_lookup(t, SLOT_FIRST_UNTYPED as u64, D).expect("lookup").expect("occupied").children;
    let free_from = kids.iter().map(|c| c.1).max().unwrap() + 1;
    for (n, &(_, slot)) in kids.iter().enumerate() {
        assert_eq!(k.cs_copy(t, ((free_from + n) as u64, D), (slot as u64, D), Rights::ALL), Ok(()));
    }
    let truth = 16usize;
    let walk = |lim: usize| k.revoke_walk_for_test(t, SLOT_FIRST_UNTYPED as u64, D, lim).expect("walk");
    let needed = (0..200).find(|&l| walk(l) == (truth, true)).expect("some limit completes");
    assert!(needed >= truth && needed <= 2 * truth + 1, "at most two steps per descendant plus one: {needed}");
    for lim in 0..needed {
        let (n, complete) = walk(lim);
        assert!(!complete, "limit {lim} (below the {needed} needed) must report INCOMPLETE");
        assert!(n <= truth, "an incomplete count never exceeds the truth");
    }
    assert_eq!(walk(needed), (truth, true), "the bound exactly");
    assert_eq!(walk(needed + 50), (truth, true));
    assert!(!walk(needed - 1).1, "bound minus one = the tree is one past the bound: incomplete");
}
