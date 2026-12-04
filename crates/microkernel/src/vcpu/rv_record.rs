// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A RISC-V VCPU'S STATE LIVES IN THE FRAME IT WAS CHARGED** (F6/F7, F28d unit RV; the x86 VCPU did the same in `record.rs`, owner ruling HYPERVISOR-PLACE-1 answer 1). A RISC-V VCPU's whole record --
//! the guest register file (`pc` and `x0..x31`), the VS-level CSR image, the pending `hvip` lines, the last exit, the exit count, the binding and the state -- is [`RV_WORDS`] words (512 bytes) at the START
//! of the frame `retype` charged for it, written and read through the object-memory window (`objmem.rs`) exactly as a notification's words are. The kernel keeps ONE index entry per VCPU (id -> frame,
//! [`VcpuHome`]) and nothing else: the 817-byte `RvVcpu` map value the kernel used to hold per VCPU (`RvH::vcpus: BTreeMap<u64, RvVcpu>`) is gone.
//!
//! The record is the same size as the x86 one ([`VCPU_WORDS`] = 64 words), and an x86 and a RISC-V VCPU share the `MAX_VCPUS` table (`rv_new` and `hv_new_rvcpu` count both), so `objmem::EMU_WORDS`
//! (which holds `MAX_VCPUS * VCPU_WORDS` words) already covers every record: no new limit, no new emulation capacity.
//!
//! **No working copy.** A function reads and writes the words it needs through the typed accessors below. The register file is the one value that is larger than a few words (33 words); callers that
//! always held an `RvRegs` (`rvcpu_regs`, `rvcpu_set_regs`, `rvcpu_exited`, `rvcpu_enter`) still do, and nothing else builds one.
//!
//! Layout (word offsets; the census below pins it):
//!   0 META   state (bits 4-7) | has exit (bit 9)      1 G-stage (EPT) id + 1 (0 = unbound)      2 TASK id + 1 (0 = unbound)      3 exits taken      4 `hvip` (the raised virtual interrupt lines)
//!   5..14 the VS-level CSR image (vsstatus, vsie, vstvec, vsscratch, vsepc, vscause, vstval, vsatp, vstimecmp)      14..47 pc, x0..x31      47..51 the last exit (scause, htval, stval, htinst)
//! Counters and offsets are `saturating_add` / `checked` arithmetic and every mask is a constant: no function here carries an overflow or shift assert (the census classifies such a function BLOCKED).
use super::record::{VcpuHome, VCPU_WORDS};
use super::*;

/// Words of one RISC-V VCPU record: 64 words = 512 bytes, one eighth of the frame it is charged (the same size as the x86 record).
pub(super) const RV_WORDS: usize = 64;

const W_META: usize = 0;
const W_EPT: usize = 1;
const W_TASK: usize = 2;
const W_EXITS: usize = 3;
const W_HVIP: usize = 4;
const W_VS: usize = 5;
const W_REGS: usize = 14;
const W_EXIT: usize = 47;

/// The words of the VS-level CSR image and of the register file (`pc` and `x0..x31`).
const VS_WORDS: usize = 9;
const REG_WORDS: usize = 33;
const EXIT_WORDS: usize = 4;

// the layout fills the record without overlap and fits the x86 record's size (so the emulated object memory already holds it)
const _: () = assert!(W_VS + VS_WORDS == W_REGS);
const _: () = assert!(W_REGS + REG_WORDS == W_EXIT);
const _: () = assert!(W_EXIT + EXIT_WORDS <= RV_WORDS);
const _: () = assert!(RV_WORDS <= VCPU_WORDS);
const _: () = assert!(RV_WORDS * 8 <= 4096);

/// META bit: there is a last exit (the four exit words are valid).
const M_EXIT: u64 = 1 << 9;

fn state_code(s: VcpuState) -> u64 {
    match s {
        VcpuState::Stopped => 0,
        VcpuState::Runnable => 1,
        VcpuState::Running => 2,
        VcpuState::Waiting => 3,
        VcpuState::Dead => 4,
    }
}

fn state_of(c: u64) -> Option<VcpuState> {
    match c {
        0 => Some(VcpuState::Stopped),
        1 => Some(VcpuState::Runnable),
        2 => Some(VcpuState::Running),
        3 => Some(VcpuState::Waiting),
        4 => Some(VcpuState::Dead),
        _ => None,
    }
}

/// An optional id as a word: the id plus one, 0 for `None`.
fn opt_word(v: Option<u64>) -> u64 {
    match v {
        Some(x) => x.saturating_add(1),
        None => 0,
    }
}

fn word_opt(w: u64) -> Option<u64> {
    w.checked_sub(1)
}

impl Kernel {
    /// The byte offset of word `i` of a record.
    fn rv_off(i: usize) -> u64 {
        (i as u64).saturating_mul(8)
    }

    /// Word `i` of RISC-V VCPU `id`'s record, for a `&mut self` caller (a refused access is counted); `None` for a VCPU that does not exist.
    fn rw(&mut self, id: u64, i: usize) -> Option<u64> {
        let frame = self.h.rv.homes.get(&id)?.frame;
        Some(self.obj_word(frame, Self::rv_off(i)))
    }

    /// [`Kernel::rw`] for a `&self` reader (a refused access reads as zero and is not counted).
    fn rw_peek(&self, id: u64, i: usize) -> Option<u64> {
        let frame = self.h.rv.homes.get(&id)?.frame;
        Some(self.obj_peek_word(frame, Self::rv_off(i)))
    }

    /// Write word `i` of VCPU `id`'s record, only when it differs (nothing for a VCPU that does not exist).
    fn rset(&mut self, id: u64, i: usize, v: u64) {
        let Some(frame) = self.h.rv.homes.get(&id).map(|h| h.frame) else { return };
        let off = Self::rv_off(i);
        if self.obj_peek_word(frame, off) != v {
            self.obj_set_word(frame, off, v);
        }
    }

    /// The state of VCPU `id`, for a `&mut self` caller. `None` for a VCPU that does not exist, or whose META holds a state no VCPU writes (a record corrupted behind the kernel's back is refused and
    /// counted as an object-memory fault, never interpreted).
    pub(super) fn rv_state(&mut self, id: u64) -> Option<VcpuState> {
        let s = state_of((self.rw(id, W_META)? >> 4) & 0xF);
        if s.is_none() {
            self.obj_fault();
        }
        s
    }

    /// [`Kernel::rv_state`] for a `&self` reader.
    pub(super) fn rv_state_peek(&self, id: u64) -> Option<VcpuState> {
        state_of((self.rw_peek(id, W_META)? >> 4) & 0xF)
    }

    /// Set VCPU `id`'s state (nothing for a VCPU that is not there); the has-exit bit is kept.
    pub(super) fn rv_set_state(&mut self, id: u64, state: VcpuState) {
        let keep = self.rw_peek(id, W_META).unwrap_or(0) & M_EXIT;
        self.rset(id, W_META, (state_code(state) << 4) | keep);
    }

    /// The G-stage (EPT) id and the task VCPU `id` is bound to (`None` inside: unbound). `None` for a VCPU that does not exist.
    pub(super) fn rv_binding_of(&self, id: u64) -> Option<(Option<u64>, Option<u64>)> {
        Some((word_opt(self.rw_peek(id, W_EPT)?), word_opt(self.rw_peek(id, W_TASK)?)))
    }

    pub(super) fn rv_put_binding(&mut self, id: u64, ept: Option<u64>, task: Option<u64>) {
        self.rset(id, W_EPT, opt_word(ept));
        self.rset(id, W_TASK, opt_word(task));
    }

    /// The guest registers (`pc`, `x0..x31`).
    pub(super) fn rv_regs_of(&self, id: u64) -> Option<RvRegs> {
        let mut r = RvRegs { pc: self.rw_peek(id, W_REGS)?, x: [0; 32] };
        for (i, x) in r.x.iter_mut().enumerate() {
            *x = self.rw_peek(id, W_REGS.saturating_add(1).saturating_add(i)).unwrap_or(0);
        }
        Some(r)
    }

    pub(super) fn rv_put_regs(&mut self, id: u64, r: &RvRegs) {
        // PLANT `plant_rv_record_heap_copy`: a heap copy of the register file on every save (the heap census convicts it).
        #[cfg(feature = "plant_rv_record_heap_copy")]
        {
            let _ = core::hint::black_box(alloc::boxed::Box::leak(alloc::boxed::Box::new(*r)));
        }
        self.rset(id, W_REGS, r.pc);
        for (i, x) in r.x.iter().enumerate() {
            self.rset(id, W_REGS.saturating_add(1).saturating_add(i), *x);
        }
    }

    /// The last exit, `None` when there was none (or the VCPU does not exist).
    pub(super) fn rv_exit_of(&self, id: u64) -> Option<RvExit> {
        if self.rw_peek(id, W_META)? & M_EXIT == 0 {
            return None;
        }
        Some(RvExit {
            scause: self.rw_peek(id, W_EXIT)?,
            htval: self.rw_peek(id, W_EXIT.saturating_add(1))?,
            stval: self.rw_peek(id, W_EXIT.saturating_add(2))?,
            htinst: self.rw_peek(id, W_EXIT.saturating_add(3))?,
        })
    }

    pub(super) fn rv_put_exit(&mut self, id: u64, x: &RvExit) {
        self.rset(id, W_EXIT, x.scause);
        self.rset(id, W_EXIT.saturating_add(1), x.htval);
        self.rset(id, W_EXIT.saturating_add(2), x.stval);
        self.rset(id, W_EXIT.saturating_add(3), x.htinst);
        let meta = self.rw_peek(id, W_META).unwrap_or(0);
        self.rset(id, W_META, meta | M_EXIT);
    }

    /// How many exits VCPU `id` has had.
    pub(super) fn rv_exits_of(&self, id: u64) -> Option<u64> {
        self.rw_peek(id, W_EXITS)
    }

    pub(super) fn rv_bump_exits(&mut self, id: u64) {
        if let Some(n) = self.rw_peek(id, W_EXITS) {
            self.rset(id, W_EXITS, n.saturating_add(1));
        }
    }

    /// The raised virtual interrupt lines (an `hvip` image).
    pub(super) fn rv_hvip_of(&self, id: u64) -> Option<u64> {
        self.rw_peek(id, W_HVIP)
    }

    pub(super) fn rv_put_hvip(&mut self, id: u64, hvip: u64) {
        self.rset(id, W_HVIP, hvip);
    }

    /// The VS-level CSR image, in the order of [`RvVsCsrs`]'s fields.
    pub(super) fn rv_vs_of(&self, id: u64) -> Option<RvVsCsrs> {
        Some(RvVsCsrs {
            vsstatus: self.rw_peek(id, W_VS)?,
            vsie: self.rw_peek(id, W_VS.saturating_add(1))?,
            vstvec: self.rw_peek(id, W_VS.saturating_add(2))?,
            vsscratch: self.rw_peek(id, W_VS.saturating_add(3))?,
            vsepc: self.rw_peek(id, W_VS.saturating_add(4))?,
            vscause: self.rw_peek(id, W_VS.saturating_add(5))?,
            vstval: self.rw_peek(id, W_VS.saturating_add(6))?,
            vsatp: self.rw_peek(id, W_VS.saturating_add(7))?,
            vstimecmp: self.rw_peek(id, W_VS.saturating_add(8))?,
        })
    }

    pub(super) fn rv_put_vs(&mut self, id: u64, v: &RvVsCsrs) {
        self.rset(id, W_VS, v.vsstatus);
        self.rset(id, W_VS.saturating_add(1), v.vsie);
        self.rset(id, W_VS.saturating_add(2), v.vstvec);
        self.rset(id, W_VS.saturating_add(3), v.vsscratch);
        self.rset(id, W_VS.saturating_add(4), v.vsepc);
        self.rset(id, W_VS.saturating_add(5), v.vscause);
        self.rset(id, W_VS.saturating_add(6), v.vstval);
        self.rset(id, W_VS.saturating_add(7), v.vsatp);
        self.rset(id, W_VS.saturating_add(8), v.vstimecmp);
    }

    /// Write a NEW VCPU's record: the frame is zeroed first (a new VCPU never starts with what the frame held), then the META, the binding and the RESET VS image are stored (`vstimecmp` resets to all ones:
    /// a zero would be a timer that has already expired).
    pub(super) fn rv_place(&mut self, id: u64, frame: u64, legacy: bool, ept: Option<u64>, task: Option<u64>) -> bool {
        // `false` (nothing written) when the home index is full: refused, never ignored (the callers checked the shared MAX_VCPUS bound first)
        if !self.h.rv.homes.insert(id, VcpuHome { frame, legacy }) {
            return false;
        }
        // PLANT `plant_rv_scrub_missing`: a new VCPU keeps what its frame held. PLANT `plant_rv_state_on_heap`: a heap value the size of the old `RvVcpu` is kept per VCPU (the closing row convicts it).
        #[cfg(not(feature = "plant_rv_scrub_missing"))]
        self.rv_scrub(frame);
        #[cfg(feature = "plant_rv_state_on_heap")]
        {
            let _ = core::hint::black_box(alloc::boxed::Box::leak(alloc::boxed::Box::new([0u64; 103])));
        }
        self.rv_set_state(id, VcpuState::Stopped);
        self.rv_put_binding(id, ept, task);
        self.rv_put_vs(id, &RvVsCsrs::default());
        true
    }

    /// Zero the record's frame words (a dead VCPU leaves nothing behind).
    pub(super) fn rv_scrub(&mut self, frame: u64) {
        for i in 0..RV_WORDS {
            self.obj_set_word(frame, Self::rv_off(i), 0);
        }
    }

    /// A RISC-V VCPU leaves the table and its frame goes back holding nothing of it (a legacy frame returns to the allocator).
    pub(super) fn rv_drop(&mut self, id: u64) {
        let Some(home) = self.h.rv.homes.remove(&id) else { return };
        #[cfg(not(feature = "plant_rv_drop_noscrub"))]
        self.rv_scrub(home.frame);
        if home.legacy {
            let _ = self.spaces.free_frame(home.frame);
        }
    }

    /// The ids of every RISC-V VCPU in a fixed array (and how many): a walk over them loads each record by id, with no allocation.
    pub(super) fn rv_ids(&self) -> ([u64; MAX_VCPUS], usize) {
        let mut ids = [0u64; MAX_VCPUS];
        let mut n = 0usize;
        // DESTROY-HEAP-1 kind B (R7): a counted cursor over the index (`first_from`), a constant range of MAX_VCPUS (the index holds at most that many), no iterator adaptor
        let mut cursor = 0u64;
        for _ in 0..MAX_VCPUS {
            let Some((k, _)) = self.h.rv.homes.first_from(cursor) else { break };
            if let Some(slot) = ids.get_mut(n) {
                *slot = k;
            }
            n = n.saturating_add(1);
            cursor = k.saturating_add(1);
        }
        (ids, n)
    }

    /// **The PHYSICAL address of the frame RISC-V VCPU `id`'s record lives in**: its charged frame for a retyped VCPU. Read-only, for the tests that read that frame through the memory they attached.
    pub fn rvcpu_frame(&self, id: u64) -> Option<u64> {
        self.h.rv.homes.get(&id).map(|h| self.spaces.real_phys(h.frame))
    }
}
