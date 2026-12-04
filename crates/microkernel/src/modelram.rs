// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A FLAT RAM WINDOW FOR A MODEL-ARENA KERNEL** (KERNEL-firmware-OBJMEM-1). A kernel built on the MODEL arena ([`crate::Kernel::init_in_with_arena`]) keeps the state of its objects at
//! model addresses `FRAME_ARENA_BASE + n * FRAME_SIZE`. Until now a machine image that built one had that state kept by the host EMULATION (a sparse table of 118,224 word pairs, 1.8 MiB of
//! heap in every image that linked it). This window is the machine's answer: a plain buffer of exactly the arena's frames, attached with [`crate::Kernel::attach_object_memory`], so the
//! machine build can drop the emulation altogether (the `host-emu` feature, HOST-EMU-SPLIT-1).
//!
//! Everything here is safe code over a `Vec<u64>`: a read or write outside `[FRAME_ARENA_BASE, FRAME_ARENA_BASE + frames * 4096)`, or one that straddles its end, is REFUSED (the kernel
//! counts it as an object-memory fault), never wrapped and never clamped.
use crate::userwalk::PhysMem;
use crate::FRAME_ARENA_BASE;
use alloc::vec::Vec;

const FRAME_BYTES: u64 = 4096;
const WORDS_PER_FRAME: usize = (FRAME_BYTES / 8) as usize;

/// The arena's object memory: `frames` frames of zeroed words at `FRAME_ARENA_BASE`.
pub struct ModelRam {
    words: Vec<u64>,
    /// The physical address of the window's first byte (`FRAME_ARENA_BASE` for the whole-arena window of [`ModelRam::try_new`]).
    base: u64,
}

impl ModelRam {
    /// A zeroed window over `frames` frames, or `None` when the heap cannot give the buffer (never a panic: the caller decides what an image without object memory does).
    pub fn try_new(frames: usize) -> Option<Self> {
        Self::try_new_at(FRAME_ARENA_BASE, frames)
    }

    /// A zeroed window over `frames` frames starting at physical address `base` (HEAPROW-INBOX-1c: the window a MODEL kernel's boot-task reserve lives in; `None` when the heap cannot give the buffer).
    pub fn try_new_at(base: u64, frames: usize) -> Option<Self> {
        let n = frames.checked_mul(WORDS_PER_FRAME)?;
        let mut words: Vec<u64> = Vec::new();
        words.try_reserve_exact(n).ok()?;
        words.resize(n, 0);
        Some(ModelRam { words, base })
    }

    /// Frames the window covers.
    pub fn frames(&self) -> usize {
        // `checked_div`: the census (R1) cannot see that the named constant is nonzero, and a division by it would carry an assert; the divisor is 512, so the `unwrap_or` arm is unreachable
        self.words.len().checked_div(WORDS_PER_FRAME).unwrap_or(0)
    }

    /// The byte offset of `[pa, pa + len)` inside the window, or `None` if any byte of it is outside.
    fn span(&self, pa: u64, len: usize) -> Option<usize> {
        let off = pa.checked_sub(self.base)?;
        let end = off.checked_add(len as u64)?;
        let total = (self.words.len() as u64).checked_mul(8)?;
        if end > total {
            return None;
        }
        usize::try_from(off).ok()
    }
}

impl PhysMem for ModelRam {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa & 7 != 0 {
            return None;
        }
        let off = self.span(pa, 8)?;
        self.words.get(off / 8).copied()
    }

    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        let Some(off) = self.span(pa, out.len()) else { return false };
        for (i, b) in out.iter_mut().enumerate() {
            let at = off.saturating_add(i);
            let Some(w) = self.words.get(at / 8) else { return false };
            *b = (*w >> ((at % 8) * 8)) as u8;
        }
        true
    }

    /// **A MIRROR** (EPOCHS-WIRE-1; rulings EPOCHS-WIRE-1 REFINED, `Rc<RefCell<..>>` rejected): this window owns its buffer and cannot be aliased, so the epoch table gets a SEPARATE zeroed buffer
    /// over `[lo, lo + len)`: `len / 4096` frames (328 KB) of heap in a MODEL-ARENA image only (the firmware test kernel, `kernel_in_with_object_memory`). The release images run over real memory
    /// (RELEASE-REALMEM-1) and ship none; the arena frames the kernel reserved for the table stay unused in the arena's own buffer. At most ONE mirror exists per kernel
    /// (`tests/epoch_in_frames.rs` pins it: an attach asks for exactly one view and a second attach is refused before it asks). `None` when the heap cannot give the buffer or the range is not whole
    /// frames inside this window.
    fn sub_window(&self, lo: u64, len: u64) -> Option<alloc::boxed::Box<dyn PhysMem>> {
        if len == 0 || len % FRAME_BYTES != 0 || self.span(lo, usize::try_from(len).ok()?).is_none() {
            return None;
        }
        let m = ModelRam::try_new_at(lo, usize::try_from(len / FRAME_BYTES).ok()?)?;
        Some(alloc::boxed::Box::new(m))
    }

    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        let Some(off) = self.span(pa, data.len()) else { return false };
        for (i, b) in data.iter().enumerate() {
            let at = off.saturating_add(i);
            let Some(w) = self.words.get_mut(at / 8) else { return false };
            let shift = (at % 8) * 8;
            *w = (*w & !(0xFFu64 << shift)) | ((*b as u64) << shift);
        }
        true
    }
}
