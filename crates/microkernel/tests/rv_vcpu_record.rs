// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A RISC-V VCPU'S RECORD LIVES IN THE FRAME IT WAS CHARGED** (F6/F7 closing checklist, F28d unit RV; the x86 VCPU did this in `vcpu_in_frame.rs`). The RISC-V VCPU kept its whole state -- the guest
//! register file (`pc`, `x0..x31`), the VS-level CSR image, the `hvip` lines, the last exit, the exit count, the binding and the state: 817 bytes -- as a value of a kernel `BTreeMap<u64, RvVcpu>` that the
//! charged frame only ACCOUNTED for. Now it is 64 words at the START of its own frame, written through the object-memory window (`objmem.rs`); the kernel keeps one index entry (id -> frame). See
//! `microkernel/src/vcpu/rv_record.rs` for the layout.
//!
//! These tests ATTACH their own RAM and read the VCPU's frame IN THAT RAM, behind the kernel's back: a word the kernel kept anywhere else would not be there.
//!
//! THE CENSUS (each part fails if RISC-V VCPU state is heap-born):
//!   1. `an_rv_vcpus_record_lives_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero` -- every field is a word of the frame at its stated offset, and the revoke zeroes the frame.
//!   2. `driving_an_rv_vcpu_leaves_the_kernel_heap_exactly_as_it_was` -- the counting allocator: registers, VS image, interrupts, start, enter, exit, destroy: not one byte of heap is held afterwards.
//!   3. `nothing_of_an_rv_vcpu_is_outside_its_frame` -- after a full life, every nonzero word of the machine's memory is inside the one frame (the object headers excepted).
//!
//! The closing row (`heap_closing.rs`, RvVcpu: Index, was 824 B of State) and the inventory row (`vcpu/rv.rs|RvH|homes`, INDEX) are the third leg: they fail on the old map.
//! Planted faults (`plant_rv_record_heap_copy`, `plant_rv_scrub_missing`) turn parts 1-3 RED by name.
#![forbid(unsafe_code)]
#![allow(deprecated)] // `spawn` is the retained first-party boot spawn the sibling kernel tests use

use synthyrion_capauth::SealedCap;
use synthyrion_caps::Rights;
use microkernel::{Kernel, PhysMem, RetypeKind, RevokeStep, RvExit, RvRegs, RvVirq, RvVsCsrs, VcpuState, FRAME_ARENA_BASE, RV_VSSIP, RV_VSTIP};
use std::cell::RefCell;
use std::rc::Rc;

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA_FRAMES: usize = 256 + microkernel::MODEL_BOOT_RESERVE_FRAMES; // HEAPROW-INBOX unit 6: the arena the test asks for plus the 16-task boot reserve every plain constructor carries
const FRAME: u64 = 4096;
/// Words of one RISC-V VCPU record (`vcpu/rv_record.rs`) and the offsets of its fields.
const WORDS: u64 = 64;
const W_META: u64 = 0;
const W_EPT: u64 = 1;
const W_TASK: u64 = 2;
const W_EXITS: u64 = 3;
const W_HVIP: u64 = 4;
const W_VS: u64 = 5;
const W_REGS: u64 = 14;
const W_EXIT: u64 = 47;

/// The machine's memory for these tests: the whole model arena, preallocated BEFORE anything is measured, shared with the test so it can look at a frame without asking the kernel.
#[derive(Clone)]
struct Ram(Rc<RefCell<Vec<u64>>>);

impl Ram {
    fn new() -> Self {
        Ram(Rc::new(RefCell::new(vec![0u64; ARENA_FRAMES * (FRAME as usize / 8)])))
    }
    fn index(pa: u64) -> Option<usize> {
        let off = pa.checked_sub(FRAME_ARENA_BASE)?;
        (off % 8 == 0 && off < ARENA_FRAMES as u64 * FRAME).then_some((off / 8) as usize)
    }
    fn word(&self, pa: u64) -> u64 {
        self.0.borrow()[Self::index(pa).expect("inside the arena")]
    }
    fn set(&self, pa: u64, v: u64) {
        self.0.borrow_mut()[Self::index(pa).expect("inside the arena")] = v;
    }
    /// The record's words 0..64 starting at frame `f`.
    fn record(&self, f: u64) -> Vec<u64> {
        (0..WORDS).map(|i| self.word(f + 8 * i)).collect()
    }
    /// Every nonzero word of the whole arena that is NOT inside the frame at `f`: (address, value).
    fn nonzero_outside(&self, f: u64) -> Vec<(u64, u64)> {
        let m = self.0.borrow();
        (0..m.len()).filter(|&i| m[i] != 0).map(|i| (FRAME_ARENA_BASE + 8 * i as u64, m[i])).filter(|(pa, _)| *pa < f || *pa >= f + FRAME).collect()
    }
}

impl PhysMem for Ram {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        Self::index(pa).map(|i| self.0.borrow()[i])
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        for (k, b) in out.iter_mut().enumerate() {
            let a = pa + k as u64;
            let Some(w) = self.read_u64(a & !7) else { return false };
            *b = (w >> ((a & 7) * 8)) as u8;
        }
        true
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if data.len() == 8 && pa % 8 == 0 {
            let Some(i) = Self::index(pa) else { return false };
            self.0.borrow_mut()[i] = u64::from_le_bytes(data.try_into().unwrap_or([0; 8]));
            return true;
        }
        false
    }
}

struct W {
    k: Kernel,
    ram: Ram,
    ut: SealedCap,
    ept: SealedCap,
}

fn world() -> W {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.rvvcpu.record.1synt.microkernel.rvvcpu.record.1", ARENA_FRAMES);
    let ram = Ram::new();
    assert!(k.attach_object_memory(Box::new(ram.clone())).is_ok(), "the memory attaches before any object exists");
    let hv = k.sealed_hv_cap(Rights::WRITE);
    let ept = k.ept_create(&hv).expect("a G-stage space");
    let ut = k.create_root_untyped_for(32, 32).expect("a region");
    W { k, ram, ut, ept }
}

/// Retype a RISC-V VCPU: (VCPU capability, VCPU id, its frame).
fn rvcpu(w: &mut W) -> (SealedCap, u64, u64) {
    let obj = w.k.retype(&w.ut, RetypeKind::RvVcpu, 1).expect("a RISC-V VCPU").remove(0);
    let cap = w.k.vcpu_cap(&obj).expect("its capability");
    let id = cap.object();
    let f = w.k.rvcpu_frame(id).expect("its frame");
    (cap, id, f)
}

fn all_regs() -> RvRegs {
    let mut r = RvRegs { pc: 0x8020_0000, x: [0; 32] };
    for (i, x) in r.x.iter_mut().enumerate().skip(1) {
        *x = 0x1000 + i as u64;
    }
    r
}

/// **The record is IN the charged frame at the stated offsets; the kernel reads it from there; the revoke leaves the frame zero.**
/// Planted faults: the record at another address / no zeroing when it is made / no scrub when it dies -> this goes RED.
#[test]
fn an_rv_vcpus_record_lives_in_its_charged_frame_and_the_revoke_leaves_that_frame_zero() {
    let mut w = world();
    let free = w.k.untyped_free_frames(&w.ut).expect("region");
    // the next frame of the region holds garbage before the retype (what an earlier holder left): the VCPU must not start with it
    let probe = w.k.retype(&w.ut, RetypeKind::Frame, 1).expect("a frame").remove(0);
    let next = w.k.retyped_frame_phys(&probe).expect("its address") + FRAME;
    for i in 0..WORDS {
        w.ram.set(next + 8 * i, 0xDEAD_0000 + i);
    }
    let (cap, id, f) = rvcpu(&mut w);
    assert_eq!(w.k.untyped_free_frames(&w.ut), Some(free - 2), "a frame and the VCPU: one frame each");
    assert_eq!(f, next, "the VCPU's record is at the frame the region was charged for it");
    // a new VCPU is a born record, whatever the frame held: Stopped, unbound, no exit, and the VS image at its RESET (vstimecmp all ones: a zero would be a timer that has already expired)
    let mut born = vec![0u64; WORDS as usize];
    born[(W_VS + 8) as usize] = u64::MAX;
    assert_eq!(w.ram.record(f), born, "a new VCPU starts as a born record");
    assert_eq!(w.k.rvcpu_state(&cap), Some(VcpuState::Stopped));
    assert_eq!(w.k.rvcpu_binding(&cap), Some((None, None)));

    // the binding is in the frame (as id + 1)
    let t = w.k.spawn();
    w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    let eid = w.k.rvcpu_binding(&cap).unwrap().0.unwrap();
    assert_eq!((w.ram.word(f + 8 * W_EPT), w.ram.word(f + 8 * W_TASK)), (eid + 1, t + 1), "the G-stage and the task are in the frame");

    // the registers are in the frame: pc at word 14, x0..x31 after it
    let regs = all_regs();
    w.k.rvcpu_set_regs(&cap, regs).expect("registers");
    assert_eq!(w.ram.word(f + 8 * W_REGS), regs.pc, "pc");
    for (i, v) in regs.x.iter().enumerate() {
        assert_eq!(w.ram.word(f + 8 * (W_REGS + 1 + i as u64)), *v, "register x{i}");
    }
    assert_eq!(w.k.rvcpu_regs(&cap), Some(regs));

    // the VS-level CSR image is in the frame, in the order of its fields
    let vs = RvVsCsrs { vsstatus: 1, vsie: 2, vstvec: 3, vsscratch: 4, vsepc: 5, vscause: 6, vstval: 7, vsatp: 8, vstimecmp: 9 };
    w.k.rvcpu_set_vs(&cap, vs).expect("vs image");
    for (i, v) in [1u64, 2, 3, 4, 5, 6, 7, 8, 9].iter().enumerate() {
        assert_eq!(w.ram.word(f + 8 * (W_VS + i as u64)), *v, "VS CSR {i}");
    }
    assert_eq!(w.k.rvcpu_vs(&cap), Some(vs));

    // the raised lines are the hvip word
    w.k.rvcpu_inject(&cap, RvVirq::Software).expect("software line");
    w.k.rvcpu_inject(&cap, RvVirq::Timer).expect("timer line");
    assert_eq!(w.ram.word(f + 8 * W_HVIP), RV_VSSIP | RV_VSTIP, "hvip is in the frame");
    assert_eq!(w.k.rvcpu_pending_hvip(&cap), Some(RV_VSSIP | RV_VSTIP));
    w.k.rvcpu_clear(&cap, RvVirq::Software).expect("clear");
    assert_eq!(w.ram.word(f + 8 * W_HVIP), RV_VSTIP, "a cleared line leaves the word");

    // the state is the META word: start makes it Runnable (state code 1 in bits 4..8)
    w.k.rvcpu_start(&cap).expect("start");
    assert_eq!(w.ram.word(f + 8 * W_META), 1 << 4, "Runnable");
    let entry = w.k.rvcpu_enter(id).expect("entered");
    assert_eq!(w.ram.word(f + 8 * W_META), 2 << 4, "Running");
    assert_eq!(entry.regs, regs, "the entry carries the registers the frame holds");
    assert_eq!(entry.vs, vs);
    assert_eq!(entry.hvip, RV_VSTIP);

    // an exit: the registers, the four exit words, the count and the has-exit bit are in the frame
    let exit = RvExit { scause: 10, htval: 0x11, stval: 0x22, htinst: 0x33 };
    let mut after = regs;
    after.pc = 0x8020_0004;
    after.x[10] = 0x77;
    let _ = w.k.rvcpu_exited(id, exit, after);
    assert_eq!(w.ram.word(f + 8 * W_REGS), 0x8020_0004, "the pc the exit reported");
    assert_eq!(w.ram.word(f + 8 * (W_REGS + 1 + 10)), 0x77, "a0");
    assert_eq!((w.ram.word(f + 8 * W_EXIT), w.ram.word(f + 8 * (W_EXIT + 1)), w.ram.word(f + 8 * (W_EXIT + 2)), w.ram.word(f + 8 * (W_EXIT + 3))), (10, 0x11, 0x22, 0x33), "the exit");
    assert_ne!(w.ram.word(f + 8 * W_META) & (1 << 9), 0, "the has-exit bit");
    assert_eq!(w.ram.word(f + 8 * W_EXITS), 1, "the exit count");
    assert_eq!(w.k.rvcpu_exit_info(&cap), Some(exit));
    assert_eq!(w.k.rvcpu_exit_count(&cap), Some(1));

    // revoking the region destroys the VCPU and leaves its frame holding nothing of it
    assert_ne!(w.ram.record(f), vec![0u64; WORDS as usize]);
    loop {
        match w.k.revoke_untyped_step(&w.ut, 64) {
            Ok(RevokeStep::Done { .. }) => break,
            Ok(RevokeStep::More { .. }) => {}
            other => panic!("the revoke failed: {other:?}"),
        }
    }
    assert_eq!(w.ram.record(f), vec![0u64; WORDS as usize], "a dead VCPU leaves nothing behind in its frame");
    assert_eq!(w.k.rvcpu_state(&cap), None, "the capability stopped verifying");
}

/// **Nothing of an RISC-V VCPU is outside the frame it was charged**: after a full life, every nonzero word of the machine's memory is inside that frame (the object headers excepted).
#[test]
fn nothing_of_an_rv_vcpu_is_outside_its_frame() {
    let mut w = world();
    let (cap, id, f) = rvcpu(&mut w);
    let t = w.k.spawn();
    w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    w.k.rvcpu_set_regs(&cap, all_regs()).unwrap();
    w.k.rvcpu_set_vs(&cap, RvVsCsrs { vsstatus: 1, vsie: 2, vstvec: 3, vsscratch: 4, vsepc: 5, vscause: 6, vstval: 7, vsatp: 8, vstimecmp: 9 }).unwrap();
    w.k.rvcpu_inject(&cap, RvVirq::External).unwrap();
    w.k.rvcpu_start(&cap).unwrap();
    w.k.rvcpu_enter(id).unwrap();
    let _ = w.k.rvcpu_exited(id, RvExit { scause: 10, htval: 1, stval: 2, htinst: 3 }, all_regs());
    assert_ne!(w.ram.record(f), vec![0u64; WORDS as usize]);
    let hdr_frames = w.k.object_header_frames();
    let outside: Vec<_> = w.ram.nonzero_outside(f).into_iter().filter(|(pa, _)| !hdr_frames.iter().any(|h| *pa >= *h && *pa < *h + FRAME)).collect();
    assert_eq!(outside, vec![], "no word of an RISC-V VCPU is outside the frame it was charged (header frames excepted)");
}

/// **THE HEAP CENSUS, MEASURED: driving a RISC-V VCPU through its whole life leaves the kernel heap exactly as it was.** Registers, the VS image, interrupt lines, start, enter, an exit, a poll: the
/// frames are the preallocated RAM, so the allocator sees only the KERNEL's heap.
/// Planted fault: a heap copy of the record on every save -> this goes RED.
#[test]
fn driving_an_rv_vcpu_leaves_the_kernel_heap_exactly_as_it_was() {
    let mut w = world();
    let (cap, id, _f) = rvcpu(&mut w);
    let t = w.k.spawn();
    w.k.rvcpu_bind(&cap, &w.k.sealed_task_cap(t, Rights::WRITE), &w.ept).expect("bind");
    // warm the kernel's containers once, so a first node is not counted by luck of order
    w.k.rvcpu_inject(&cap, RvVirq::Timer).unwrap();
    w.k.rvcpu_clear(&cap, RvVirq::Timer).unwrap();
    let regs = all_regs();
    let vs = RvVsCsrs { vsstatus: 1, vsie: 2, vstvec: 3, vsscratch: 4, vsepc: 5, vscause: 6, vstval: 7, vsatp: 8, vstimecmp: 9 };
    let (live, counts) = {
        let (_, c) = synthyrion_testalloc::measure(|| {
            w.k.rvcpu_set_regs(&cap, regs).unwrap();
            w.k.rvcpu_set_vs(&cap, vs).unwrap();
            w.k.rvcpu_inject(&cap, RvVirq::Software).unwrap();
            w.k.rvcpu_inject(&cap, RvVirq::External).unwrap();
            w.k.rvcpu_start(&cap).unwrap();
            let _ = w.k.rvcpu_enter(id).unwrap();
            assert!(w.k.rvcpu_save_vs(id, vs));
            let _ = w.k.rvcpu_state(&cap);
            let _ = w.k.rvcpu_regs(&cap);
            let _ = w.k.rvcpu_vs(&cap);
            let _ = w.k.rvcpu_exit_info(&cap);
            let _ = w.k.rvcpu_pending_hvip(&cap);
        });
        (c.bytes_allocated as i64 - c.bytes_deallocated as i64, c)
    };
    // the control: the same counter DOES see an allocation, so a zero above is a measurement and not a counter that was never fed
    let (_, control) = synthyrion_testalloc::measure(|| std::mem::forget(std::hint::black_box(Box::new([7u64; 16]))));
    assert!(control.bytes_allocated >= 128, "the counting allocator is installed and sees a 128-byte allocation");
    println!("driving a RISC-V VCPU: {} B allocated, {} B released, {live} B held", counts.bytes_allocated, counts.bytes_deallocated);
    assert_eq!(live, 0, "driving a RISC-V VCPU left {live} bytes on the kernel heap: its state is heap-born");
    assert_eq!(w.k.object_memory_faults(), 0);
}
