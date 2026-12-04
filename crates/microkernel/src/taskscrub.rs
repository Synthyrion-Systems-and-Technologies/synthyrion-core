// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **TASK FRAMES: READ-ONLY DECODE, THE SCRUBBER, JOURNAL REDO AND THE TEAR TESTS** (HEAP-1 unit 1b-2, rulings 2026-11-10). A retyped task's core, scalar and call pieces live in its object's frame.
//! Reads decode "as if recovered" and write nothing; the repair waits for the next update of the piece or for `selfheal_step`, which visits `TASK_SCRUB_PER_STEP` rows a call, so every framed row is
//! visited within `TASK_SCRUB_PERIOD_STEPS` calls (2,048 for a full table). A piece that cannot be read fails closed and is never rewritten.
use super::*;
use crate::selfheal::{TASK_SCRUB_PERIOD_STEPS, TASK_SCRUB_PER_STEP};
use crate::objhdr::HdrMem;
use crate::taskframe::{JNL_N, OFF_CORE, OFF_JNL};
use crate::taskrow::{TaskCore, CORE_BLOCK_WORDS, CORE_DATA_WORDS};

fn world(n: usize) -> (Kernel, Vec<u64>) {
    let mut k = Kernel::with_secret(*b"synt.microkernel.taskscrub.0001.synt.microkernel.taskscrub.0001.");
    let ut = k.create_root_untyped_for(crate::TASK_OBJECT_FRAMES * (n + 1), n + 1).expect("a region for the task objects");
    let caps = k.retype(&ut, RetypeKind::Task, n).expect("tasks retyped");
    let ids: Vec<u64> = caps.iter().map(|c| k.retyped_task_id(c).expect("a task id")).collect();
    (k, ids)
}

fn pa_of(k: &Kernel, id: u64) -> u64 {
    k.tasks.get(&id).and_then(|t| t.frame_pa()).expect("a framed row")
}

fn word_at(k: &Kernel, pa: u64, w: usize) -> u64 {
    k.spaces.obj_ram.rd(pa + 8 * w as u64).expect("a readable frame word")
}

fn core_of(k: &Kernel, id: u64) -> TaskCore {
    k.tasks.get(&id).expect("row").core(&k.spaces.obj_ram)
}

/// A retyped task's row IS in a frame: the three pieces are there, sealed, and a read returns what a write put.
#[test]
fn a_retyped_task_is_a_framed_row_and_a_read_returns_what_an_update_put() {
    let (mut k, ids) = world(3);
    assert_eq!(k.task_rows_by_home(), (0, 3), "every row made by retype is a frame row");
    let id = ids[1];
    let before = core_of(&k, id);
    assert!(before.awaiting_placement && before.requires_sandbox, "a retyped task is born parked and confined");
    k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| {
        c.ran = 41;
        c.weight = 7;
    });
    let after = core_of(&k, id);
    assert_eq!((after.ran, after.weight), (41, 7));
    assert_eq!(core_of(&k, ids[0]).ran, 0, "another task's frame is untouched");
}

/// **A read never writes: a damaged word is read as repaired and left alone in the frame; the scrubber then writes it back within the period.**
#[test]
fn a_read_leaves_a_damaged_word_alone_and_the_scrubber_writes_it_back_within_the_period() {
    let (mut k, ids) = world(5);
    let id = ids[3];
    let pa = pa_of(&k, id);
    let orig = core_of(&k, id);
    let w = OFF_CORE + 3;
    let good = word_at(&k, pa, w);
    HdrMem::wr(&mut k.spaces.obj_ram, pa + 8 * w as u64, good ^ (1 << 5));
    assert_eq!(core_of(&k, id), orig, "the read decodes the block as if it had been repaired");
    assert_ne!(word_at(&k, pa, w), good, "and the read wrote NOTHING: the damaged word is still in the frame");
    let period = 5usize.div_ceil(TASK_SCRUB_PER_STEP);
    assert!(period <= TASK_SCRUB_PERIOD_STEPS);
    let mut repaired = 0;
    for _ in 0..period {
        repaired += k.selfheal_step(2 * TASK_SCRUB_PER_STEP).repaired;
    }
    assert!(repaired >= 1, "the scrubber reported a repair");
    assert_eq!(word_at(&k, pa, w), good, "within {period} steps the scrubber wrote the word back");
    assert_eq!(core_of(&k, id), orig);
}

/// An update heals first: the piece it writes back is built from the REPAIRED copy, and the damage is gone afterwards.
#[test]
fn an_update_repairs_before_it_writes() {
    let (mut k, ids) = world(2);
    let id = ids[0];
    let pa = pa_of(&k, id);
    let good = word_at(&k, pa, OFF_CORE + 1);
    HdrMem::wr(&mut k.spaces.obj_ram, pa + 8 * (OFF_CORE + 1) as u64, good ^ (1 << 40));
    k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| c.ran = 9);
    assert_eq!(core_of(&k, id).ran, 9);
    // the whole block verifies again (no damaged word left behind by the update): the scrubber finds nothing to repair or condemn
    let rows_clean = k.selfheal_step(2 * TASK_SCRUB_PER_STEP);
    assert_eq!(rows_clean.unrepairable, 0, "nothing is damaged after the update");
}

/// **A committed journal is redone at the next scrub AND at the next update.** An update stopped after its journal committed (the target block only partly written): a read sees the NEW value
/// (read through the journal); the scrub finishes the write and clears the journal; the same on another task is finished by that task's next update.
#[test]
fn a_pending_committed_journal_is_redone_at_the_next_scrub_and_at_the_next_update() {
    let (mut k, ids) = world(4);
    let (a, b) = (ids[0], ids[1]);
    for id in [a, b] {
        // the update stops after its journal committed and 5 words of the target block were written
        let mut n = core_of(&k, id);
        n.ran = 77;
        k.tasks.get_mut(&id).expect("row").test_stop_core(&mut k.spaces.obj_ram, &n, 5);
        assert_eq!(core_of(&k, id).ran, 77, "a read goes THROUGH the committed journal");
        let pa = pa_of(&k, id);
        assert_ne!(word_at(&k, pa, OFF_JNL + JNL_N + 1), 0, "the journal is still pending in the frame (the read wrote nothing)");
    }
    // the scrub finishes task a
    for _ in 0..4usize.div_ceil(TASK_SCRUB_PER_STEP) {
        k.selfheal_step(2 * TASK_SCRUB_PER_STEP);
    }
    for id in [a, b] {
        let pa = pa_of(&k, id);
        // (the scrub visited both rows within the period: the journal commit word is clear)
        assert_eq!(word_at(&k, pa, OFF_JNL + JNL_N + 1), 0, "the journal was redone and cleared");
        let sealed = crate::taskrow::seal_words(&core_of(&k, id).words(), pa.wrapping_add(OFF_CORE as u64));
        for (i, w) in sealed.iter().enumerate() {
            assert_eq!(word_at(&k, pa, OFF_CORE + i), *w, "block word {i} is the sealed NEW block");
        }
    }
    // and at the next UPDATE: a third task
    let c = ids[2];
    let mut n = core_of(&k, c);
    n.ran = 55;
    k.tasks.get_mut(&c).expect("row").test_stop_core(&mut k.spaces.obj_ram, &n, 5);
    k.tasks.get_mut(&c).expect("row").update_core(&mut k.spaces.obj_ram, |x| x.weight = 3);
    let got = core_of(&k, c);
    assert_eq!((got.ran, got.weight), (55, 3), "the next update finished the interrupted one and then applied its own");
    let pa = pa_of(&k, c);
    assert_eq!(word_at(&k, pa, OFF_JNL + JNL_N + 1), 0);
}

/// A torn block that PASSES every per-word check and the parity, with an intact block-check word: the block check (and its own check) refuse it.
fn torn_core_block(k: &mut Kernel, id: u64) -> (u64, [u64; CORE_BLOCK_WORDS]) {
    let pa = pa_of(k, id);
    let orig = core_of(k, id);
    let mut c2 = orig;
    c2.ran = 1000;
    c2.weight = 9;
    c2.pass = 5;
    c2.aspace_root = 0x1000;
    c2.vault_ops = 7;
    let (ow, nw) = (orig.words(), c2.words());
    let diff: Vec<usize> = (0..CORE_DATA_WORDS).filter(|i| ow[*i] != nw[*i]).collect();
    assert!(diff.len() >= 2, "the two cores differ in at least two words");
    let mut mixed = ow;
    mixed[diff[0]] = nw[diff[0]];
    assert!(mixed != ow && mixed != nw);
    let old_block: Vec<u64> = (0..CORE_BLOCK_WORDS).map(|i| word_at(k, pa, OFF_CORE + i)).collect();
    let m = crate::taskrow::seal_words(&mixed, pa.wrapping_add(OFF_CORE as u64));
    let mut forged = [0u64; CORE_BLOCK_WORDS];
    forged.copy_from_slice(&m);
    // the block-check word (the block's last) and ITS OWN check stay the OLD block's: intact and disagreeing with the mixed data. Check values sit two to a word from word D (low half first):
    // the block check's own check is value D + 1, in word D + (D + 1) / 2, in the high half when D + 1 is odd (D = 8: word 12, high half) and the low half when it is even (D = 9: word 14, low half)
    let last = CORE_BLOCK_WORDS - 1;
    forged[last] = old_block[last];
    let (val, low, high) = (CORE_DATA_WORDS + 1, 0x0000_0000_FFFF_FFFFu64, 0xFFFF_FFFF_0000_0000u64);
    let cw = CORE_DATA_WORDS + val / 2;
    forged[cw] = if val % 2 == 1 { (m[cw] & low) | (old_block[cw] & high) } else { (m[cw] & high) | (old_block[cw] & low) };
    for (i, w) in forged.iter().enumerate() {
        HdrMem::wr(&mut k.spaces.obj_ram, pa + 8 * (OFF_CORE + i) as u64, *w);
    }
    (pa, forged)
}

/// **The tear tests at the frame level** (the scrubber AND the update path, as the ruling asks): a torn block is never accepted, never rewritten.
/// Planted fault `plant_rowseal_heal_rewrites_any_mismatch`: heal rewrites the block check over the torn data and blesses it -> every assertion below that the frame is unchanged fails.
#[test]
fn a_torn_block_with_an_intact_block_check_is_corrupt_through_a_read_an_update_and_the_scrubber() {
    let (mut k, ids) = world(2);
    let id = ids[1];
    let (pa, forged) = torn_core_block(&mut k, id);
    let snapshot = |k: &Kernel| -> Vec<u64> { (0..CORE_BLOCK_WORDS).map(|i| word_at(k, pa, OFF_CORE + i)).collect() };
    assert_eq!(snapshot(&k), forged.to_vec());
    // a read: fail closed, nothing written
    assert_eq!(core_of(&k, id), TaskCore::dead(), "a torn block reads as the dead task");
    assert_eq!(snapshot(&k), forged.to_vec(), "the read wrote nothing");
    // an update: the closure runs on the dead value, the frame is not written
    let seen = k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| {
        let was = *c;
        c.ran = 123;
        was
    });
    assert_eq!(seen, TaskCore::dead(), "the update saw the fail-closed value, not the torn data");
    assert_eq!(snapshot(&k), forged.to_vec(), "the update did not rewrite a torn block");
    // the scrubber: counts it unrepairable and rewrites nothing
    let mut unrepairable = 0;
    for _ in 0..2usize.div_ceil(TASK_SCRUB_PER_STEP) {
        unrepairable += k.selfheal_step(2 * TASK_SCRUB_PER_STEP).unrepairable;
    }
    assert!(unrepairable >= 1, "the scrubber reported the piece as unrepairable");
    assert_eq!(snapshot(&k), forged.to_vec(), "the scrubber did not rewrite a torn block");
}

/// **After the seal, spawn and retype grow only FRAME rows** (TASK-HEAP-ROW-BOUND-1 (c)): the heap rows are exactly the ones the spawn paths made before the hand-off, counted by
/// `heap_row_tasks`, and every row made after is a frame row. Planted fault `plant_task_retype_heap_row`: the retype path makes a heap row -> the frame count stays behind -> RED.
#[test]
#[allow(deprecated)]
fn after_the_seal_every_new_task_row_is_a_frame_row() {
    // names a boot-task reserve (the plain model constructors keep the legacy heap boot rows until the model default is flipped)
    let mut k = Kernel::with_secret_model_boot_reserve(*b"synt.microkernel.taskseal.0001..synt.microkernel.taskseal.0001..", crate::DEFAULT_MODEL_ARENA_FRAMES, 4);
    let rt = k.boot_root_task(&[64], &[], 4).expect("boot");
    let (h0, f0) = k.task_rows_by_home();
    assert_eq!((h0, f0), (0, 1), "the root task is a FRAME row: born in the boot-task reserve (HEAPROW-INBOX-1c), no task row is a heap row");
    assert_eq!(k.heap_row_tasks(), 1, "the counter counts the boot-reserve slots used (the root task)");
    let ut = rt.untyped[0];
    assert!(k.retype(&ut, RetypeKind::Task, 2).is_ok());
    assert_eq!(k.task_rows_by_home(), (0, 3));
    assert_eq!(k.seal_object_creation(&rt.spawn), Ok(()));
    assert_eq!(k.spawn(), NO_TASK);
    assert_eq!(k.spawn_authorized(&rt.spawn, false, 1), Err(SysResult::Denied));
    assert!(k.retype(&ut, RetypeKind::Task, 2).is_ok());
    let (h, f) = k.task_rows_by_home();
    assert_eq!((h, f), (0, 5), "after the seal only frame rows were added");
    assert_eq!(k.heap_row_tasks(), 1, "the boot-reserve slots used are exactly the ones the pre-seal spawn paths took");
}


// ======================================= SCHED-FRAME-SCAN-1 C: the fast read of the core and scalar pieces, against the full read =======================================

/// **The fast read never accepts what the full read would not, and never reads another value.** For the core piece (18 words) and the scalar piece (51 words) of a framed row: every single-bit flip of every word
/// (the fast read answers `None` for each one, because the block no longer verifies, and `core` / `x` -- fast then full -- answer exactly what the full read answers: the repaired value), a pending journal commit
/// (fast `None`), and 4,000 random multi-word damages (whenever the fast read answers `Some`, the full read answers the same value; the combined read always equals the full read). The count is asserted.
/// Planted fault `plant_sched_fast_read_unverified` (the fast read decodes without verifying) -> RED: a flipped word is accepted.
#[test]
fn the_fast_piece_read_is_the_full_read_over_every_damage() {
    use crate::taskframe::{OFF_JNL, OFF_X};
    use crate::taskrow::CORE_BLOCK_WORDS;
    use crate::ipcx::taskxrow::X_BLOCK_WORDS;
    let (mut k, ids) = world(3);
    let id = ids[1];
    k.tasks.get_mut(&id).expect("row").update_core(&mut k.spaces.obj_ram, |c| {
        c.ran = 41;
        c.weight = 7;
    });
    let pa = pa_of(&k, id);
    let mut flips = 0usize;
    let mut accepted_damaged = 0usize;
    for (off, words) in [(OFF_CORE, CORE_BLOCK_WORDS), (OFF_X, X_BLOCK_WORDS)] {
        // clean block: fast == full
        let t = k.tasks.get(&id).expect("row");
        assert_eq!(crate::tasktable::fast_core(&k.spaces.obj_ram, pa), Some(t.core_slow(&k.spaces.obj_ram)), "clean core");
        assert_eq!(crate::tasktable::fast_x(&k.spaces.obj_ram, pa), Some(t.x_slow(&k.spaces.obj_ram)), "clean x");
        for w in 0..words {
            for bit in 0..64u32 {
                let a = pa + 8 * (off + w) as u64;
                let good = word_at(&k, pa, off + w);
                HdrMem::wr(&mut k.spaces.obj_ram, a, good ^ (1u64 << bit));
                let t = k.tasks.get(&id).expect("row");
                let fast_c = crate::tasktable::fast_core(&k.spaces.obj_ram, pa);
                let fast_x = crate::tasktable::fast_x(&k.spaces.obj_ram, pa);
                if (off == OFF_CORE && fast_c.is_some()) || (off == OFF_X && fast_x.is_some()) {
                    accepted_damaged += 1;
                }
                assert_eq!(t.core(&k.spaces.obj_ram), t.core_slow(&k.spaces.obj_ram), "core: word {w} bit {bit} of piece at {off}");
                assert_eq!(t.x(&k.spaces.obj_ram), t.x_slow(&k.spaces.obj_ram), "x: word {w} bit {bit} of piece at {off}");
                HdrMem::wr(&mut k.spaces.obj_ram, a, good);
                flips += 1;
            }
        }
    }
    assert_eq!(accepted_damaged, 0, "the fast read accepted a block whose seal does not verify");
    assert_eq!(flips, (CORE_BLOCK_WORDS + X_BLOCK_WORDS) * 64);
    // a pending journal: the fast read steps aside
    let commit = pa + 8 * (OFF_JNL + JNL_N + 1) as u64;
    HdrMem::wr(&mut k.spaces.obj_ram, commit, 0xDEAD_BEEF);
    assert!(crate::tasktable::fast_core(&k.spaces.obj_ram, pa).is_none() && crate::tasktable::fast_x(&k.spaces.obj_ram, pa).is_none(), "a pending journal sends the read down the full path");
    HdrMem::wr(&mut k.spaces.obj_ram, commit, 0);
    // random multi-word damage
    let mut s = 0x0FA5_7EAD_1234_5678_u64;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    let mut random_cases = 0usize;
    for _ in 0..4000 {
        let (off, words) = if next() % 2 == 0 { (OFF_CORE, CORE_BLOCK_WORDS) } else { (OFF_X, X_BLOCK_WORDS) };
        let n = 1 + (next() % 4) as usize;
        let mut saved = Vec::new();
        for _ in 0..n {
            let w = (next() % words as u64) as usize;
            let a = pa + 8 * (off + w) as u64;
            let good = word_at(&k, pa, off + w);
            saved.push((a, good));
            HdrMem::wr(&mut k.spaces.obj_ram, a, good ^ next());
        }
        let t = k.tasks.get(&id).expect("row");
        if let Some(f) = crate::tasktable::fast_core(&k.spaces.obj_ram, pa) {
            assert_eq!(f, t.core_slow(&k.spaces.obj_ram), "a fast core answer is the full read's");
        }
        if let Some(f) = crate::tasktable::fast_x(&k.spaces.obj_ram, pa) {
            assert_eq!(f, t.x_slow(&k.spaces.obj_ram), "a fast x answer is the full read's");
        }
        assert_eq!(t.core(&k.spaces.obj_ram), t.core_slow(&k.spaces.obj_ram));
        assert_eq!(t.x(&k.spaces.obj_ram), t.x_slow(&k.spaces.obj_ram));
        for (a, good) in saved.into_iter().rev() {
            HdrMem::wr(&mut k.spaces.obj_ram, a, good);
        }
        random_cases += 1;
    }
    assert_eq!(random_cases, 4000);
}
