// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE CHARGE BOUNDS THE HEAP, MEASURED** (F6/F7-f, lane SMP+SCHED, 2026-10-29). The F6/F7 rows state the remaining gap at the mechanism: a retyped object's STATE
//! (task row, inbox, notification word, scheduling context, CNode slots) lives in kernel `BTreeMap`s / `Vec`s that the frames charged to its region only ACCOUNT for.
//! Until that state lives in the charged frames themselves, the claim "the charge accounts for it" must at least be TRUE, and nothing measured it. This binary
//! installs the workspace's counting allocator and measures, per object kind, the kernel heap bytes each retype leaves LIVE against the bytes it charged the region
//! (`frames * 4096`), retyping until the region is exhausted, and then that revoking the region gives the heap back.
//!
//! What it shows: the heap the kernel holds for objects is bounded by the memory users were charged (so heap exhaustion needs untyped memory the user was given), and
//! deletion returns it. What it does NOT show: that the state lives IN the charged memory (seL4's property) -- the gap stays open, now with a measured bound.
//! Strength: HOST-TESTED. Planted faults (`plants_heap_charge.py`, 4 of 4 RED): a CNode charged one frame at every size (the defect this test found), the per-slot bound below a
//! slot's cost, a task object charged one frame instead of `TASK_OBJECT_FRAMES`, the revoke not retiring tasks.
#![forbid(unsafe_code)]

use microkernel::{Kernel, ObjError, RetypeKind, RevokeStep};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const FRAME: u64 = 4096;
const REGION: usize = 64;

fn kinds() -> Vec<(&'static str, RetypeKind)> {
    vec![
        ("task", RetypeKind::Task),
        ("notification", RetypeKind::Notification),
        ("scheduling context", RetypeKind::SchedContext { budget: 2, period: 10 }),
        ("CNode of 16 slots", RetypeKind::CNode { bits: 4 }),
        ("CNode of 256 slots", RetypeKind::CNode { bits: 8 }),
        ("frame", RetypeKind::Frame),
    ]
}

/// Live bytes a scope left behind (allocated minus released), never negative.
fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

/// **Every retype leaves at most what it charged live on the kernel heap, for every object kind, until the region is full; the revoke gives it back.**
/// Planted faults: a CNode charged one frame; the slot bound too low; a task charged ONE frame (its inbox alone is larger); the revoke keeps the retired tasks' rows.
#[test]
fn every_retyped_object_holds_no_more_kernel_heap_than_its_region_was_charged_and_the_revoke_returns_it() {
    let mut report = Vec::new();
    for (name, kind) in kinds() {
        let mut k = Kernel::with_secret(*b"synt.microkernel.heap.charge.v01synt.microkernel.heap.charge.v01");
        let ut = k.create_root_untyped(REGION).expect("a region");
        // warm the kernel's maps once with an object from ANOTHER region, so a map's first node is not counted against the kernel kind under test only by luck of order
        let warm = k.create_root_untyped(16).expect("a warm-up region");
        let _ = k.retype(&warm, kind, 1);
        let (mut made, mut charged, mut held, mut worst) = (0u64, 0u64, 0i64, 0i64);
        loop {
            let free0 = k.untyped_free_frames(&ut).expect("region");
            let dense0 = k.object_dense_claimed();
            let (r, c) = synthyrion_testalloc::measure(|| k.retype(&ut, kind, 1).map(|v| v.len()));
            match r {
                Ok(1) => {}
                Err(ObjError::Exhausted) => break,
                other => panic!("{name}: retype answered {other:?}"),
            }
            let frames = (free0 - k.untyped_free_frames(&ut).expect("region")) as u64;
            // the returned capability vector is dropped by `measure`'s closure result only after it returns: count only what the KERNEL keeps
            // HEADER-WIRING-1: the dense blocks are the HOST's stand-in for physical frames. On the machine build the frame an object's state lives in is real memory the region was charged for, not
            // kernel heap, so a stand-in Box the host allocates for it is not heap the KERNEL holds: counting it would measure the host. It is subtracted (4 KiB per claimed block); real heap above the charge
            // still fails (planted fault `plant_task_heap_vec`: a Vec left on the task row).
            let dense = (k.object_dense_claimed() as i64 - dense0 as i64) * FRAME as i64;
            let kept = live(&c) - dense;
            assert!(frames > 0, "{name}: a retype charged nothing");
            worst = worst.max(kept);
            made += 1;
            charged += frames * FRAME;
            held += kept;
            // CUMULATIVE, not per object: a container that doubles its capacity takes a burst on one retype (measured 2026-10-29: the 9th notification left 7,596 B
            // live for its 4,096 B charge) that the objects before it had been charged for
            assert!(held <= charged as i64, "{name} after {made} objects: the kernel keeps {held} heap bytes for {charged} bytes charged");
        }
        assert!(made > 0, "{name}: nothing was made");
        assert!(held <= charged as i64, "{name}: {held} live heap bytes for {charged} charged");
        // the revoke gives the heap back: at most a map node's worth may stay (a BTreeMap keeps no capacity, a node is freed when empty)
        let dense_before_revoke = k.object_dense_claimed();
        let (r, c) = synthyrion_testalloc::measure(|| loop {
            match k.revoke_untyped_step(&ut, 64) {
                Ok(RevokeStep::Done { .. }) => break Ok(()),
                Ok(_) => continue,
                Err(e) => break Err(e),
            }
        });
        assert_eq!(r, Ok(()), "{name}: the revoke finished");
        // (the dense stand-ins released with the objects are the host's, not kernel heap: they are not counted as heap returned)
        let returned = -live(&c) - (dense_before_revoke as i64 - k.object_dense_claimed() as i64) * FRAME as i64;
        assert!(returned >= held - (worst.max(1024)), "{name}: {held} heap bytes were held, the revoke returned only {returned}");
        report.push(format!("{name}: {made} made, worst {worst} B kept per object, {held} B held for {charged} B charged, {returned} B returned by the revoke"));
    }
    for line in &report {
        println!("{line}");
    }
}

/// The machine's memory for the F6/F7-g measurement: preallocated BEFORE anything is measured, so the counting allocator sees only the kernel's own heap (on a machine this is
/// the region's frames, which no allocator gives out).
struct Ram(Vec<u64>);

impl microkernel::PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        let i = pa.checked_sub(microkernel::FRAME_ARENA_BASE)? / 8;
        self.0.get(i as usize).copied()
    }
    fn read(&self, _pa: u64, _out: &mut [u8]) -> bool {
        false
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        let Some(off) = pa.checked_sub(microkernel::FRAME_ARENA_BASE) else { return false };
        match (self.0.get_mut((off / 8) as usize), <[u8; 8]>::try_from(data)) {
            (Some(w), Ok(b)) => {
                *w = u64::from_le_bytes(b);
                true
            }
            _ => false,
        }
    }
}

/// Live kernel heap per object, averaged over a region's worth of retypes of `kind`, with the object memory attached.
fn heap_per_object(kind: RetypeKind) -> (i64, u64) {
    const ARENA: usize = 512;
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.heap.charge.v02synt.microkernel.heap.charge.v02", ARENA);
    assert!(k.attach_object_memory(Box::new(Ram(vec![0; ARENA * 512]))).is_ok());
    let ut = k.create_root_untyped(REGION).expect("a region");
    let warm = k.create_root_untyped(16).expect("a warm-up region");
    let _ = k.retype(&warm, kind, 1);
    let (mut made, mut held) = (0i64, 0i64);
    loop {
        let (r, c) = synthyrion_testalloc::measure(|| k.retype(&ut, kind, 1).map(|v| v.len()));
        match r {
            Ok(1) => {}
            Err(ObjError::Exhausted) => break,
            other => panic!("retype answered {other:?}"),
        }
        made += 1;
        held += live(&c);
    }
    assert!(made > 8, "a region's worth of objects");
    assert_eq!(k.object_memory_faults(), 0);
    (held / made, k.object_memory_faults())
}

/// **F6/F7-g: a retyped NOTIFICATION keeps its state in its frame, not on the kernel heap.** Per object it leaves live on the heap no more than a plain FRAME object does (the
/// region's own bookkeeping, the object header) plus the one index entry (notification id -> frame): its word, bound task and waiter queue take no heap.
/// Measured before F6/F7-g: the notification row (word, waiter `VecDeque`, bound task) was a heap value in a `BTreeMap`. Planted fault: a heap shadow of the state -> this goes RED.
#[test]
fn a_retyped_notification_keeps_its_state_in_its_frame_not_on_the_kernel_heap() {
    let (frame, _) = heap_per_object(RetypeKind::Frame);
    let (ntfn, _) = heap_per_object(RetypeKind::Notification);
    println!("live kernel heap per object: frame {frame} B, notification {ntfn} B");
    // the index entry: 16 B of key and value plus its share of a B-tree node
    assert!(ntfn - frame <= 40, "a notification keeps {ntfn} B of kernel heap, a frame object {frame} B: more than the index entry, so state is on the heap");
}
