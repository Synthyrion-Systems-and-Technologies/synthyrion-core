// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The VMM's side of the kernel gate (F27a U8 unit 3a): everything the user-level VMM needs from the kernel, as gate calls ONLY -- no `Kernel` method, no shared memory with the arch layer. A VMM
//! written against [`GateVcpu`] is a user program: it holds capabilities in its own CSpace (a VCPU, a guest-RAM EPT, frames, its own endpoint) and calls the gate with a cptr and a depth.
//!
//! The protocol is the kernel's (`microkernel/src/vcpu.rs`, `gate_virt.rs`): the guest runs when the arch layer enters the VCPU bound to its task; a VM-exit reaches the VMM as a FAULT
//! MESSAGE on its own endpoint (`receive`, selector 37, record kind 7); the VMM reads the exit (`vcpu_exit_info` 77) and registers (`vcpu_regs` 76), changes them (`vcpu_set_regs` 75) or the
//! guest's EPT (`ept_map_frame` 132) or injects a vector (`vcpu_inject` 129), and answers the one-shot reply (`reply` 35): word 0 resumes the guest, any other word stops it. The first entry is
//! `vcpu_start` (78). [`GateVcpu`] implements [`crate::run::Vcpu`] and [`crate::run::PageHost`], so the SAME run loop (`run::ExitLoop`) that the host tests and the boot scene use drives it.
//!
//! [`Sys`] is the transport: one gate call (selector, presented cptr, depth, four register arguments -> status, value) and the VMM's own memory for the records the kernel reads and writes.
//! At ring 3 `call` is the trap instruction and `put` / `get` are ordinary loads and stores; in a host test it is `Kernel::kernel_gate`. Written without indexing or unchecked arithmetic.

use crate::mem::{GuestMemory, MemError};
use crate::run::{PageHost, Vcpu};
use crate::vmm::{ExitCtx, GuestExit};
use alloc::vec::Vec;
use hypervisor::runloop::GuestRegs;

/// Gate selectors this module uses (the definition is `synthyrion_abi::def`; the numbers are pinned by `synthyrion_abi/tests/wired_matches_dispatcher.rs`).
pub const SEL_REPLY: u64 = 35;
pub const SEL_RECEIVE: u64 = 37;
pub const SEL_MAP_FRAME: u64 = 87;
pub const SEL_FRAME_UNMAP: u64 = 92;
pub const SEL_VCPU_SET_REGS: u64 = 75;
pub const SEL_VCPU_REGS: u64 = 76;
pub const SEL_VCPU_EXIT_INFO: u64 = 77;
pub const SEL_VCPU_START: u64 = 78;
pub const SEL_VCPU_INJECT: u64 = 129;
pub const SEL_EPT_MAP_FRAME: u64 = 132;
/// `receive` answers the record kind in `value`: 7 = a fault (here: a VM-exit).
pub const RECV_FAULT: u64 = 7;
/// Words of `vcpu_exit_info` and of the register image.
const EXIT_WORDS: usize = 5;
const REG_WORDS: usize = 18;
/// Guest-RAM pages are mapped read + write + execute (GUEST-WX-1: the EPT capability must carry the named right).
const PERMS_RWX: u64 = 7;
const STATUS_OK: u64 = 0;
/// Basic exit reasons (Intel SDM Vol.3 Appendix C) as the kernel reports them.
const REASON_CPUID: u64 = 10;
const REASON_HLT: u64 = 12;
const REASON_IO: u64 = 30;
const REASON_RDMSR: u64 = 31;
const REASON_WRMSR: u64 = 32;
const REASON_EPT_VIOLATION: u64 = 48;

/// One gate call and the VMM's own memory.
pub trait Sys {
    /// `rax` = `selector`, `rdi` = `cptr`, `r9` = `depth`, `rsi, rdx, r10, r8` = `args`; returns (`status`, `value`).
    fn call(&mut self, selector: u64, cptr: u64, depth: u64, args: [u64; 4]) -> (u64, u64);
    /// Store bytes in the VMM's own memory. `false`: the address is not the VMM's.
    fn put(&mut self, addr: u64, bytes: &[u8]) -> bool;
    /// Load bytes from the VMM's own memory.
    fn get(&self, addr: u64, out: &mut [u8]) -> bool;
}

/// The VMM's capability addresses in its own CSpace (all resolved at `depth` bits).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slots {
    pub depth: u64,
    /// The VCPU capability (Task kind, READ | WRITE).
    pub vcpu: u64,
    /// The guest-RAM EPT capability (MAP, and the named right EXECUTE for guest W+X).
    pub ept: u64,
    /// The VMM's own endpoint (READ): VM-exits arrive here.
    pub endpoint: u64,
}

/// **The CSpace layout a VMM domain is started with** (the boot scene installs the capabilities at exactly these slots of the domain's root CNode, resolved at [`LAYOUT_DEPTH`] bits).
pub const LAYOUT_DEPTH: u64 = 4;
pub const LAYOUT_TASK: u64 = 3;
pub const LAYOUT_VCPU: u64 = 4;
pub const LAYOUT_EPT: u64 = 5;
pub const LAYOUT_ENDPOINT: u64 = 6;
/// Frame capabilities are in slots `LAYOUT_FRAME0 ..= LAYOUT_FRAMES_END` (eight of them): the frame for guest page number `n` is slot `LAYOUT_FRAME0 + n`.
pub const LAYOUT_FRAME0: u64 = 7;
pub const LAYOUT_FRAMES_END: u64 = 14;
/// The guest's entry point: the VCPU's registers are set to this RIP by whoever creates the VCPU (the boot scene), and the VMM's first entry keeps it.
pub const GUEST_ENTRY_RIP: u64 = 0x1000;
/// The slots as a [`Slots`] value.
pub const LAYOUT: Slots = Slots { depth: LAYOUT_DEPTH, vcpu: LAYOUT_VCPU, ept: LAYOUT_EPT, endpoint: LAYOUT_ENDPOINT };

/// A defect to plant (a deliberately broken adapter, so a named test can be shown to convict it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    None,
    /// The register image is never written back: what the VMM computed for the guest is lost.
    SkipSetRegs,
    /// Every answer to the fault is "stop" (a non-zero reply word).
    ReplyStops,
    /// `map_page` takes the last frame it holds instead of the frame of THAT guest page: with the guest's RAM also viewed by the VMM through the same frames (`map_ram`, a hardware guest), the
    /// guest would run on different memory than the VMM wrote.
    PopOrder,
    /// A guest page is mapped with read + write only: no execute, so a guest that runs code from its RAM faults forever.
    NoExecPerm,
    /// `map_ram` does not take the VMM's own mapping back when the guest-EPT half is refused: the VMM keeps a view of a frame the guest does not have.
    NoRollback,
}

/// Why the adapter could not continue (kept for the caller to read after `enter` returned `None`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GateFailure {
    /// A gate call answered a status other than OK: the selector and the status.
    Call { selector: u64, status: u64 },
    /// `receive` answered something that is not a fault record (empty, a message, a call...): the kind.
    NotAFault(u64),
    /// The VMM's own memory refused a record.
    Memory,
}

pub struct GateVcpu<S: Sys> {
    sys: S,
    slots: Slots,
    /// Address in the VMM's own memory of a scratch area of at least 160 bytes (the largest record is 18 words).
    scratch: u64,
    /// Frame capabilities (cptrs) not yet given to the guest, handed out last-first.
    frames: Vec<u64>,
    started: bool,
    plant: Plant,
    pub failure: Option<GateFailure>,
    /// Gate calls made so far.
    pub calls: u64,
    /// Pages given to the guest.
    pub pages_mapped: u64,
}

fn words_to_bytes<const N: usize, const B: usize>(w: &[u64; N]) -> [u8; B] {
    let mut o = [0u8; B];
    for (chunk, x) in o.chunks_exact_mut(8).zip(w.iter()) {
        chunk.copy_from_slice(&x.to_le_bytes());
    }
    o
}

fn bytes_to_words<const N: usize>(b: &[u8]) -> [u64; N] {
    let mut o = [0u64; N];
    for (w, chunk) in o.iter_mut().zip(b.chunks_exact(8)) {
        let mut a = [0u8; 8];
        a.copy_from_slice(chunk);
        *w = u64::from_le_bytes(a);
    }
    o
}

impl<S: Sys> GateVcpu<S> {
    pub fn new(sys: S, slots: Slots, scratch: u64, frames: Vec<u64>) -> GateVcpu<S> {
        GateVcpu { sys, slots, scratch, frames, started: false, plant: Plant::None, failure: None, calls: 0, pages_mapped: 0 }
    }

    pub fn with_plant(mut self, plant: Plant) -> GateVcpu<S> {
        self.plant = plant;
        self
    }

    pub fn sys(&self) -> &S {
        &self.sys
    }

    pub fn sys_mut(&mut self) -> &mut S {
        &mut self.sys
    }

    fn call(&mut self, selector: u64, cptr: u64, args: [u64; 4]) -> Result<u64, ()> {
        self.calls = self.calls.saturating_add(1); // a diagnostic counter
        let (status, value) = self.sys.call(selector, cptr, self.slots.depth, args);
        if status != STATUS_OK {
            self.failure = Some(GateFailure::Call { selector, status });
            return Err(());
        }
        Ok(value)
    }

    fn read_words<const N: usize, const B: usize>(&mut self) -> Result<[u64; N], ()> {
        let mut buf = [0u8; B];
        if !self.sys.get(self.scratch, &mut buf) {
            self.failure = Some(GateFailure::Memory);
            return Err(());
        }
        Ok(bytes_to_words::<N>(&buf))
    }

    /// Write the context's registers to the VCPU (rip, rsp is not carried by `ExitCtx`: it is read back first and kept).
    fn set_regs(&mut self, ctx: &ExitCtx, rsp: u64) -> Result<(), ()> {
        if self.plant == Plant::SkipSetRegs {
            return Ok(());
        }
        let g = &ctx.regs;
        let img: [u64; REG_WORDS] = [ctx.rip, rsp, ctx.rflags, g.rax, g.rcx, g.rdx, g.rbx, g.rbp, g.rsi, g.rdi, g.r8, g.r9, g.r10, g.r11, g.r12, g.r13, g.r14, g.r15];
        let bytes: [u8; REG_WORDS * 8] = words_to_bytes(&img);
        if !self.sys.put(self.scratch, &bytes) {
            self.failure = Some(GateFailure::Memory);
            return Err(());
        }
        self.call(SEL_VCPU_SET_REGS, self.slots.vcpu, [self.scratch, 0, 0, 0]).map(|_| ())
    }

    /// The VCPU's current register image: (rip, rsp, rflags, the 15 general registers).
    fn get_regs(&mut self) -> Result<[u64; REG_WORDS], ()> {
        self.call(SEL_VCPU_REGS, self.slots.vcpu, [self.scratch, 0, 0, 0])?;
        self.read_words::<REG_WORDS, { REG_WORDS * 8 }>()
    }

    /// Answer the fault the last `receive` took: word 0 resumes the guest, anything else stops it.
    fn reply(&mut self, word: u64) -> Result<(), ()> {
        let w = if self.plant == Plant::ReplyStops { 1 } else { word };
        self.call(SEL_REPLY, 0, [w, 0, 0, 0]).map(|_| ())
    }

    /// End the run: reply to the fault the VMM holds with a non-zero word (the guest stops). Returns whether the kernel accepted it.
    pub fn finish(&mut self) -> bool {
        self.call(SEL_REPLY, 0, [1, 0, 0, 0]).is_ok()
    }

    /// Queue interrupt vector `vector` on the VCPU (`vcpu_inject`); the kernel delivers it at the first entry the guest can take it.
    pub fn inject(&mut self, vector: u8) -> bool {
        self.call(SEL_VCPU_INJECT, self.slots.vcpu, [u64::from(vector), 0, 0, 0]).is_ok()
    }

    fn decode(&mut self, ex: [u64; EXIT_WORDS], regs: [u64; REG_WORDS]) -> (GuestExit, ExitCtx) {
        let [reason, qualification, gpa, rip, instr_len] = ex;
        let [_, _, rflags, rax, rcx, rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15] = regs;
        let guest = GuestRegs { rax, rcx, rdx, rbx, rbp, rsi, rdi, r8, r9, r10, r11, r12, r13, r14, r15 };
        let exit = match reason {
            REASON_CPUID => GuestExit::Cpuid,
            REASON_IO => GuestExit::Io { qualification },
            REASON_RDMSR => GuestExit::Msr { write: false },
            REASON_WRMSR => GuestExit::Msr { write: true },
            REASON_HLT => GuestExit::Hlt,
            REASON_EPT_VIOLATION => GuestExit::EptViolation { gpa, write: qualification & hypervisor::EPTQ_ACCESS_WRITE != 0 },
            other => GuestExit::Other { reason: u32::try_from(other).unwrap_or(u32::MAX) },
        };
        (exit, ExitCtx { regs: guest, rip, instr_len: u32::try_from(instr_len).unwrap_or(0), rflags })
    }
}

impl<S: Sys> Vcpu for GateVcpu<S> {
    /// Resume (or start) the guest from `ctx` and wait for its next exit, with gate calls only.
    fn enter(&mut self, ctx: &ExitCtx) -> Option<(GuestExit, ExitCtx)> {
        self.failure = None;
        // the stack pointer is not part of `ExitCtx`: keep the one the VCPU already has
        let rsp = self.get_regs().ok()?.get(1).copied().unwrap_or(0);
        self.set_regs(ctx, rsp).ok()?;
        if self.started {
            self.reply(0).ok()?;
        } else {
            self.call(SEL_VCPU_START, self.slots.vcpu, [0, 0, 0, 0]).ok()?;
            self.started = true;
        }
        // the next exit arrives as a fault message on the VMM's own endpoint
        let kind = self.call(SEL_RECEIVE, self.slots.endpoint, [self.scratch, 0, 0, 0]).ok()?;
        if kind != RECV_FAULT {
            self.failure = Some(GateFailure::NotAFault(kind));
            return None;
        }
        self.call(SEL_VCPU_EXIT_INFO, self.slots.vcpu, [self.scratch, 0, 0, 0]).ok()?;
        let ex = self.read_words::<EXIT_WORDS, { EXIT_WORDS * 8 }>().ok()?;
        let regs = self.get_regs().ok()?;
        Some(self.decode(ex, regs))
    }
}

impl<S: Sys> PageHost for GateVcpu<S> {
    /// Back guest page `gpa` with ITS frame: the frame the VMM holds for page number `gpa >> 12` (`frames[n]`; 0 = none), via `ept_map_frame` on the guest-RAM EPT capability. A page the VMM holds no frame
    /// for is refused. The 1:1 choice is what lets the VMM's own view of guest RAM (and a hardware guest) be the same memory.
    fn map_page(&mut self, gpa: u64) -> bool {
        let frame = if self.plant == Plant::PopOrder {
            let Some(f) = self.frames.pop() else { return false };
            f
        } else {
            let Ok(idx) = usize::try_from(gpa >> 12) else { return false };
            match self.frames.get(idx).copied() {
                Some(f) if f != 0 => f,
                _ => return false,
            }
        };
        let perms = if self.plant == Plant::NoExecPerm { 3 } else { PERMS_RWX };
        if self.call(SEL_EPT_MAP_FRAME, self.slots.ept, [gpa, frame, perms, 0]).is_err() {
            return false;
        }
        self.pages_mapped = self.pages_mapped.saturating_add(1); // a diagnostic counter
        true
    }
}

impl<S: Sys> GateVcpu<S> {
    /// **Give the guest one RAM frame, and keep a view of it for the VMM.** The frame (a capability the VMM holds) is mapped into the VMM's OWN address space at `vmm_va` (row 87, read-write data;
    /// `task_cptr` is the VMM's Task capability for its own space) and into the guest's EPT at `gpa` (row 132, read + write + execute by the named right): the SAME frame, so what the VMM stores
    /// through `vmm_va` (the loader, device models) is what the guest reads at `gpa`. All or nothing: when the EPT half is refused the VMM's mapping is taken back (row 92).
    pub fn map_ram(&mut self, frame: u64, gpa: u64, vmm_va: u64, task_cptr: u64) -> bool {
        if self.call(SEL_MAP_FRAME, frame, [task_cptr, vmm_va, 1, 0]).is_err() {
            return false;
        }
        if self.call(SEL_EPT_MAP_FRAME, self.slots.ept, [gpa, frame, PERMS_RWX, 0]).is_err() {
            if self.plant != Plant::NoRollback {
                let _ = self.call(SEL_FRAME_UNMAP, frame, [task_cptr, vmm_va, 0, 0]);
            }
            return false;
        }
        self.pages_mapped = self.pages_mapped.saturating_add(1); // a diagnostic counter
        true
    }
}

/// **The guest's RAM as the VMM sees it:** guest-physical address `gpa` is at `va_base + gpa` in the VMM's own address space (the frames were mapped there by [`GateVcpu::map_ram`]), so
/// the loader and the device models read and write guest memory with ordinary loads and stores through [`Sys::get`] / [`Sys::put`]. A range outside `[0, len)` is refused, never wrapped.
pub struct GuestRam<'a, S: Sys> {
    sys: &'a mut S,
    va_base: u64,
    len: u64,
}

impl<'a, S: Sys> GuestRam<'a, S> {
    pub fn new(sys: &'a mut S, va_base: u64, len: u64) -> GuestRam<'a, S> {
        GuestRam { sys, va_base, len }
    }

    /// The VMM address of `[gpa, gpa + n)`, or `None` when it leaves the RAM (or the arithmetic overflows).
    fn va(&self, gpa: u64, n: usize) -> Option<u64> {
        let end = gpa.checked_add(u64::try_from(n).ok()?)?;
        if end > self.len {
            return None;
        }
        self.va_base.checked_add(gpa)
    }
}

impl<S: Sys> GuestMemory for GuestRam<'_, S> {
    fn read(&self, gpa: u64, out: &mut [u8]) -> Result<(), MemError> {
        let va = self.va(gpa, out.len()).ok_or(MemError::OutOfRange)?;
        if self.sys.get(va, out) { Ok(()) } else { Err(MemError::OutOfRange) }
    }

    fn write(&mut self, gpa: u64, data: &[u8]) -> Result<(), MemError> {
        let va = self.va(gpa, data.len()).ok_or(MemError::OutOfRange)?;
        if self.sys.put(va, data) { Ok(()) } else { Err(MemError::OutOfRange) }
    }
}

/// **The real-minus-model delta for a run of frames** (a hardware guest): the kernel's frame arena numbers its frames with MODEL physical addresses; the guest's EPT must point at REAL memory. When
/// the frames the VMM holds for guest pages 0, 1, 2, ... are consecutive in the arena (`model[i] == model[0] + i * frame_bytes`) they sit consecutively in the real region starting at `real_base`,
/// and the delta (real minus model) is one number. Returns it; `None` when the list is empty, a frame is out of sequence, or the arithmetic overflows. PLANT knob: `allow_gaps` accepts a gap.
pub fn consecutive_delta(model: &[u64], frame_bytes: u64, real_base: u64, allow_gaps: bool) -> Option<i128> {
    let first = *model.first()?;
    for (i, m) in model.iter().enumerate() {
        let want = first.checked_add(u64::try_from(i).ok()?.checked_mul(frame_bytes)?)?;
        if *m != want && !allow_gaps {
            return None;
        }
    }
    Some(i128::from(real_base) - i128::from(first))
}
