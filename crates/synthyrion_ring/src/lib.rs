// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE PURE CORE OF THE KERNEL'S ASYNCHRONOUS SUBMISSION/COMPLETION RING** (lane ASYNC-RING, owner ruling L5-PREFREEZE-1, 2026-10-22).
//! Design: `docs/kernel/SYNTHYRION_ASYNC_RING_2026-10-22.md` (read it first).
//!
//! This crate is everything about the ring that does NOT need the kernel: the layout, the index arithmetic, the trust rules and the budget. It touches the outside world through
//! exactly two traits:
//!
//! * [`RingMem`], a window onto the OWNER task's memory (the kernel's `UserMem`): every access is checked by the implementor and answers `false` outside memory the owner holds.
//!   The core never keeps an address between calls.
//! * [`Server`], the per-selector function the trap path uses (`Kernel::serve`): the ring decodes each submission into a [`Call`] and hands it to the SAME function, so there is one
//!   copy of every call's logic.
//!
//! **What this core guarantees (each has a plant, `tests/`):**
//! 1. *Indices are never trusted.* `sq_tail` and `cq_head` are read from user memory exactly ONCE per [`Ring::enter`]; the authoritative `sq_head` and `cq_tail` live in [`Ring`]
//!    (kernel memory) and the copies in the shared header are a write-only mirror that is never read back. `pending` and `cq_used` are bounded against the ring size before use;
//!    a slot is always `index & mask`.
//! 2. *A submission is copied once* (64 bytes into a local) and the copy is what is validated and used; a user rewriting the slot afterwards changes nothing.
//! 3. *At most [`ENTER_BUDGET`] submissions per call* (the preemption bound, as `cnode_revoke_step`); the call returns and the user calls again.
//!    *At most ONE heavy submission per call* (RING-ONE-HEAVY-1): a heavy selector ([`Server::heavy`]) is served once, outside the loop; a second heavy entry stays queued, in order, for the next call.
//! 4. *Consumed if and only if completed.* The completion slot is probed (written with [`IN_FLIGHT`]) BEFORE the call is served, and the kernel's `sq_head` and `cq_tail` advance
//!    together only after the final completion is written. A full completion queue stops the batch; nothing is ever overwritten.
//! 5. *A `LINK` chain stops at the first failure*: the rest of the chain completes [`CANCELED`] without being served; the cancel state survives a budget boundary.
//! 6. *Only ring-eligible selectors are served* ([`Server::ringable`]); anything else completes [`NOT_RINGABLE`] and is not served.
//!
//! `no_std`, no allocation, no unsafe, no `unwrap`/`expect`, no indexing that can panic. The only loop with a variable bound is the per-call loop, counted by [`ENTER_BUDGET`] (it serves light entries only).
#![no_std]
#![forbid(unsafe_code)]

/// Most entries a ring may have is `1 << RING_MAX_BITS`.
pub const RING_MAX_BITS: u8 = 8;
/// Submissions served per `ring_enter` call at most.
pub const ENTER_BUDGET: u64 = 32;
/// Light submissions served BEHIND the call's one heavy entry at most (RING-ONE-HEAVY-1): the call serves `ENTER_BUDGET` before it and this many after, sharing the one `ENTER_BUDGET`.
pub const AFTER_HEAVY_BUDGET: u64 = 8;
/// Bytes of the shared header.
pub const HDR_BYTES: u64 = 64;
/// Bytes of one submission entry (8 words).
pub const SQE_BYTES: u64 = 64;
/// Bytes of one completion entry (4 words).
pub const CQE_BYTES: u64 = 32;
/// `"SYNTHYRIONRING"` little-endian, header word 0.
pub const MAGIC: u64 = u64::from_le_bytes(*b"SYNTRING");
/// Layout version, header word 1.
pub const VERSION: u64 = 1;
/// The frame size the object is charged in.
pub const FRAME_BYTES: u64 = 4096;

/// Header word offsets (bytes). `sq_tail` and `cq_head` are written by USER code; `sq_head` and `cq_tail` are the kernel's mirror, never read back.
pub const H_SQ_ENTRIES: u64 = 16;
pub const H_CQ_ENTRIES: u64 = 24;
pub const H_SQ_TAIL: u64 = 32;
pub const H_SQ_HEAD: u64 = 40;
pub const H_CQ_HEAD: u64 = 48;
pub const H_CQ_TAIL: u64 = 56;

/// Submission flag: if this entry does not complete `OK`, the rest of its chain (up to and including the first entry without `LINK`) completes `CANCELED`.
pub const FLAG_LINK: u64 = 1;
/// Every flag bit the ring defines; any other bit completes `INVALID` and the entry is not served.
pub const FLAGS_KNOWN: u64 = FLAG_LINK;

/// Status words (the numbers are `synthyrion_abi::def::status`; the kernel pins them equal in a test).
pub const OK: u64 = 0;
pub const INVALID: u64 = 2;
pub const RING_FULL: u64 = 19;
pub const CANCELED: u64 = 20;
pub const NOT_RINGABLE: u64 = 21;
/// The status a completion slot holds between its probe write and its final write. Never a real status.
pub const IN_FLIGHT: u64 = u64::MAX;

/// A window onto the owner's memory. Both calls answer `false` (and transfer nothing) unless the whole range is memory the owner may access.
pub trait RingMem {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool;
    fn write(&mut self, addr: u64, data: &[u8]) -> bool;
}

/// One submission, decoded: what the trap path's `GateCall` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Call {
    pub selector: u32,
    pub cptr: u64,
    pub depth: u64,
    pub args: [u64; 4],
}

/// The per-selector function. `serve` is the SAME function the trap path calls; `ringable` is `RING_OK`.
pub trait Server {
    /// May a ring carry this selector? (`false` for anything that can block, yield, retire the caller or open a ring.)
    fn ringable(&self, selector: u32) -> bool;
    /// **RING-ONE-HEAVY-1.** Is this selector HEAVY: can its arm run the destroy queue or a revoke round (delete, revoke, retype-over, the overwriting copy, move or mutate)? A heavy selector is
    /// served by [`Server::serve_heavy`], at most once per [`Ring::enter`]; every other ringable selector is light and is served by [`Server::serve_light`].
    fn heavy(&self, selector: u32) -> bool;
    /// Serve one LIGHT call as the ring's owner: `(status, value)` exactly as the trap path would put in `rax`, `rdx`. It is only ever given a selector for which [`Server::heavy`] is `false`.
    fn serve_light(&mut self, call: &Call) -> (u64, u64);
    /// Serve one HEAVY call as the ring's owner (same answer as the trap path). [`Ring::enter`] calls it at most once per call, from outside its serving loop.
    fn serve_heavy(&mut self, call: &Call) -> (u64, u64);
}

/// Why a ring cannot be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GeometryError {
    /// `sq_bits` or `cq_bits` is 0 or above [`RING_MAX_BITS`], or the completion queue is smaller than the submission queue.
    BadBits,
}

/// The result of one `enter`: the status word, the number consumed and the number still pending.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entered {
    pub status: u64,
    pub consumed: u64,
    pub pending: u64,
}

impl Entered {
    /// The `rdx` value: `consumed | pending << 32` (pending saturates at `u32::MAX`).
    pub const fn value(&self) -> u64 {
        let p = if self.pending > u32::MAX as u64 { u32::MAX as u64 } else { self.pending };
        (self.consumed & 0xFFFF_FFFF) | (p << 32)
    }
}

/// The kernel-private state of one ring. The user cannot reach any of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ring {
    sq_bits: u8,
    cq_bits: u8,
    /// Free-running count of submissions consumed. AUTHORITATIVE.
    sq_head: u64,
    /// Free-running count of completions posted. AUTHORITATIVE. (One completion per consumed submission.)
    cq_tail: u64,
    /// A `LINK` chain failed and its remaining entries are being cancelled (survives a budget boundary).
    cancelling: bool,
    /// A completion could not be written after its probe succeeded: the ring is dead; every later `enter` answers `INVALID`.
    faulted: bool,
}

/// The little-endian word at byte `off` of `buf` (bytes past the end read as zero; every caller passes in-range offsets).
fn le_at(buf: &[u8], off: usize) -> u64 {
    let mut v = 0u64;
    let mut j = 0usize;
    while j < 8 {
        if let Some(b) = buf.get(off.saturating_add(j)) {
            v |= u64::from(*b) << (8 * j as u32);
        }
        j += 1;
    }
    v
}

/// Store `w` little-endian at byte `off` of `buf` (a store past the end is dropped; every caller passes in-range offsets).
fn put_at(buf: &mut [u8], off: usize, w: u64) {
    let bytes = w.to_le_bytes();
    let mut j = 0usize;
    while j < 8 {
        if let (Some(d), Some(b)) = (buf.get_mut(off.saturating_add(j)), bytes.get(j)) {
            *d = *b;
        }
        j += 1;
    }
}

/// `base + region + slot * size`, or `None` if any step overflows.
fn slot_addr(base: u64, region: u64, slot: u64, size: u64) -> Option<u64> {
    let o = slot.checked_mul(size)?;
    let o = o.checked_add(region)?;
    base.checked_add(o)
}

fn refused(pending: u64) -> Entered {
    Entered { status: INVALID, consumed: 0, pending }
}

fn read_word<M: RingMem>(mem: &M, addr: Option<u64>) -> Option<u64> {
    let mut b = [0u8; 8];
    if mem.read(addr?, &mut b) {
        Some(le_at(&b, 0))
    } else {
        None
    }
}

impl Ring {
    /// A new ring of `1 << sq_bits` submission and `1 << cq_bits` completion entries. `1 <= sq_bits <= cq_bits <= RING_MAX_BITS`.
    pub const fn new(sq_bits: u8, cq_bits: u8) -> Result<Ring, GeometryError> {
        Ring::new_at(sq_bits, cq_bits, 0)
    }

    /// As [`Ring::new`] with the free-running indices starting at `start` (a test hook for the wrap of the counters; the user's header must start there too).
    pub const fn new_at(sq_bits: u8, cq_bits: u8, start: u64) -> Result<Ring, GeometryError> {
        if sq_bits == 0 || sq_bits > RING_MAX_BITS || cq_bits < sq_bits || cq_bits > RING_MAX_BITS {
            return Err(GeometryError::BadBits);
        }
        Ok(Ring { sq_bits, cq_bits, sq_head: start, cq_tail: start, cancelling: false, faulted: false })
    }

    /// The ring's whole state as five words, for a kernel that keeps it in the frame of its ring object (F6F7 Ring unit): geometry and the two flags packed in word 0
    /// (`sq_bits | cq_bits << 8 | cancelling << 16 | faulted << 17`), then the two authoritative counters.
    pub const fn parts(&self) -> [u64; 3] {
        [(self.sq_bits as u64) | ((self.cq_bits as u64) << 8) | ((self.cancelling as u64) << 16) | ((self.faulted as u64) << 17), self.sq_head, self.cq_tail]
    }

    /// The ring [`Ring::parts`] described, or `None` for a word that no ring could have produced (bad geometry, a bit above the two flags): a frame that was damaged reads as no ring.
    pub const fn from_parts(p: [u64; 3]) -> Option<Ring> {
        let w = p[0];
        if w >> 18 != 0 {
            return None;
        }
        let (sq_bits, cq_bits) = ((w & 0xFF) as u8, ((w >> 8) & 0xFF) as u8);
        match Ring::new_at(sq_bits, cq_bits, 0) {
            Ok(mut r) => {
                r.sq_head = p[1];
                r.cq_tail = p[2];
                r.cancelling = (w >> 16) & 1 == 1;
                r.faulted = (w >> 17) & 1 == 1;
                Some(r)
            }
            Err(_) => None,
        }
    }

    pub const fn sq_entries(&self) -> u64 {
        1u64 << self.sq_bits
    }
    pub const fn cq_entries(&self) -> u64 {
        1u64 << self.cq_bits
    }
    /// The authoritative consumed count.
    pub const fn sq_head(&self) -> u64 {
        self.sq_head
    }
    /// The authoritative posted count.
    pub const fn cq_tail(&self) -> u64 {
        self.cq_tail
    }
    pub const fn is_faulted(&self) -> bool {
        self.faulted
    }
    pub const fn is_cancelling(&self) -> bool {
        self.cancelling
    }

    /// Byte offset of the first submission entry.
    pub const fn sq_base(&self) -> u64 {
        HDR_BYTES
    }
    /// Byte offset of the first completion entry.
    pub const fn cq_base(&self) -> u64 {
        HDR_BYTES + self.sq_entries() * SQE_BYTES
    }
    /// Total bytes of the ring memory.
    pub const fn total_bytes(&self) -> u64 {
        self.cq_base() + self.cq_entries() * CQE_BYTES
    }
    /// Frames the ring object is charged (1 ..= 7).
    pub const fn frames(&self) -> u64 {
        self.total_bytes().div_ceil(FRAME_BYTES)
    }

    /// Write the initial header (magic, version, sizes, indices at the starting count) at `base`. `false` if the memory is not writable.
    pub fn init_header<M: RingMem>(&self, mem: &mut M, base: u64) -> bool {
        let mut h = [0u8; HDR_BYTES as usize];
        let words = [MAGIC, VERSION, self.sq_entries(), self.cq_entries(), self.sq_head, self.sq_head, self.cq_tail, self.cq_tail];
        let mut i = 0usize;
        while i < 8 {
            if let Some(w) = words.get(i) {
                put_at(&mut h, i * 8, *w);
            }
            i += 1;
        }
        mem.write(base, &h)
    }

    /// **`ring_enter`**: serve at most `min(n, pending, ENTER_BUDGET)` submissions of the ring at `base` through `srv`, posting one completion each. See the crate documentation.
    ///
    /// **RING-ONE-HEAVY-1.** A submission whose selector is [`Server::heavy`] (one that can run the destroy queue or a revoke round) is served at most ONCE per call, and only by
    /// [`Server::serve_heavy`], which is called from ONE place, outside the counted loop. The call is: light entries (`serve_light`, the loop of [`Ring::serve_lights`]) up to the first heavy
    /// one; that heavy entry, once; light entries again behind it (a second pass of the same loop, sharing the one budget); and the call returns. A second heavy entry is never touched: it and
    /// everything behind it stay queued, in order (not even probed), and the next `enter` continues from there. Nothing is refused. The bound is two light passes of `ENTER_BUDGET` plus one heavy.
    pub fn enter<M: RingMem, S: Server>(&mut self, mem: &mut M, srv: &mut S, base: u64, n: u64) -> Entered {
        if self.faulted {
            return refused(0);
        }
        // the two user indices, once each.
        let tail = read_word(mem, base.checked_add(H_SQ_TAIL));
        let chead = read_word(mem, base.checked_add(H_CQ_HEAD));
        let (Some(sq_tail), Some(cq_head)) = (tail, chead) else {
            return refused(0);
        };
        #[cfg(feature = "plant_ring_trusts_mirror")]
        let sq_head_used = match read_word(mem, base.checked_add(H_SQ_HEAD)) {
            Some(v) => v,
            None => return refused(0),
        };
        #[cfg(not(feature = "plant_ring_trusts_mirror"))]
        let sq_head_used = self.sq_head;
        // bound both counts against the ring before using either.
        let pending = sq_tail.wrapping_sub(sq_head_used);
        let cq_used = self.cq_tail.wrapping_sub(cq_head);
        #[cfg(not(feature = "plant_ring_pending_unbounded"))]
        if pending > self.sq_entries() {
            return refused(0);
        }
        if cq_used > self.cq_entries() {
            return refused(pending);
        }
        // the budget.
        #[cfg(not(feature = "plant_ring_budget_unenforced"))]
        let todo = n.min(pending).min(ENTER_BUDGET);
        #[cfg(feature = "plant_ring_budget_unenforced")]
        let todo = n.min(pending);
        let mut p = Pass { left: todo, consumed: 0, cq_used, stopped_full: false, heavy: None };
        // light entries up to the first heavy one; that heavy entry (once); light entries behind it.
        let mut ok = self.serve_lights(mem, srv, base, &mut p);
        if ok {
            if let Some(e) = p.heavy.take() {
                ok = self.serve_one_heavy(mem, srv, &e, &mut p);
                if ok {
                    ok = self.serve_lights_after(mem, srv, base, &mut p);
                    // a second heavy entry stays queued: not probed, not consumed.
                    p.heavy = None;
                }
            }
        }
        if !ok {
            return Entered { status: INVALID, consumed: p.consumed, pending: pending.saturating_sub(p.consumed) };
        }
        // the mirror: write-only, best effort, never read back.
        if let Some(a) = base.checked_add(H_SQ_HEAD) {
            let _ = mem.write(a, &self.sq_head.to_le_bytes());
        }
        if let Some(a) = base.checked_add(H_CQ_TAIL) {
            let _ = mem.write(a, &self.cq_tail.to_le_bytes());
        }
        let status = if p.consumed == 0 && p.stopped_full { RING_FULL } else { OK };
        Entered { status, consumed: p.consumed, pending: pending.saturating_sub(p.consumed) }
    }

    /// **The serving loop** (counted by [`ENTER_BUDGET`]): serve light entries, in order, until the call's budget is spent, the completion queue is full, the next entry is HEAVY (it is left in
    /// `p.heavy`, unprobed and unconsumed) or something fails (`false`: the caller answers `INVALID`).
    fn serve_lights<M: RingMem, S: Server>(&mut self, mem: &mut M, srv: &mut S, base: u64, p: &mut Pass) -> bool {
        p.heavy = None;
        for _ in 0..p.left {
            match self.serve_one_light(mem, srv, base, p) {
                Light::Served => {}
                Light::Halt => break,
                Light::Fail => return false,
            }
        }
        true
    }

    /// **The serving loop BEHIND the heavy entry**: the same step, at most [`AFTER_HEAVY_BUDGET`] entries (the rest of the budget waits for the next call). The cap keeps the bound
    /// `ENTER_BUDGET + AFTER_HEAVY_BUDGET` light entries plus one heavy entry (RING-ONE-HEAVY-1), which fits u64 with the largest heavy arm.
    fn serve_lights_after<M: RingMem, S: Server>(&mut self, mem: &mut M, srv: &mut S, base: u64, p: &mut Pass) -> bool {
        p.heavy = None;
        for _ in 0..AFTER_HEAVY_BUDGET {
            if p.left == 0 {
                break;
            }
            match self.serve_one_light(mem, srv, base, p) {
                Light::Served => {}
                Light::Halt => break,
                Light::Fail => return false,
            }
        }
        true
    }

    /// One step of a light pass: the next submission, probed, served by `serve_light` (or answered without serving) and posted. A heavy entry is NOT served: it is left in `p.heavy` and the pass halts.
    fn serve_one_light<M: RingMem, S: Server>(&mut self, mem: &mut M, srv: &mut S, base: u64, p: &mut Pass) -> Light {
        #[cfg(not(feature = "plant_ring_cq_overwrite"))]
        if p.cq_used >= self.cq_entries() {
            p.stopped_full = true;
            return Light::Halt;
        }
        #[cfg(feature = "plant_ring_reread_tail")]
        {
            // the plant: the loop trusts a FRESH read of the user's tail instead of the snapshot
            if let Some(t) = read_word(mem, base.checked_add(H_SQ_TAIL)) {
                if t.wrapping_sub(self.sq_head) == 0 {
                    return Light::Halt;
                }
            }
        }
        // the submission, copied once and decoded; nothing is probed or served yet.
        let Some(e) = self.fetch(mem, base) else {
            return Light::Fail;
        };
        let route = self.route(srv, &e);
        // RING-ONE-HEAVY-1: a light pass never serves a heavy entry; it stops here. (The plant serves it in the loop, like a light one: every heavy entry of the ring in one call.)
        #[cfg(not(feature = "plant_ring_heavy_uncapped"))]
        if let Route::Heavy = route {
            p.heavy = Some(e);
            return Light::Halt;
        }
        // the completion slot is probed BEFORE anything is served.
        #[cfg(not(feature = "plant_ring_probe_skipped"))]
        if !self.probe(mem, &e) {
            return Light::Fail;
        }
        let (status, value) = match route {
            Route::Done(s, v) => (s, v),
            Route::Light => srv.serve_light(&e.call),
            #[cfg(feature = "plant_ring_heavy_uncapped")]
            Route::Heavy => srv.serve_heavy(&e.call),
            // never reached: the step returned at a heavy entry above. Fail closed.
            #[cfg(not(feature = "plant_ring_heavy_uncapped"))]
            Route::Heavy => (INVALID, 0),
        };
        if !self.post(mem, &e, status, value) {
            return Light::Fail;
        }
        p.cq_used = p.cq_used.wrapping_add(1);
        p.consumed = p.consumed.saturating_add(1);
        p.left = p.left.saturating_sub(1);
        Light::Served
    }

    /// The one heavy entry of a call: probed, served by [`Server::serve_heavy`], posted. `false`: the probe or the completion write was refused.
    fn serve_one_heavy<M: RingMem, S: Server>(&mut self, mem: &mut M, srv: &mut S, e: &Entry, p: &mut Pass) -> bool {
        if !self.probe(mem, e) {
            return false;
        }
        let (status, value) = srv.serve_heavy(&e.call);
        if !self.post(mem, e, status, value) {
            return false;
        }
        p.cq_used = p.cq_used.wrapping_add(1);
        p.consumed = p.consumed.saturating_add(1);
        p.left = p.left.saturating_sub(1);
        true
    }

    /// The submission at `sq_head`: its slot (masked), ONE 64-byte read, decoded; and the completion slot it will be answered in. `None` when either address overflows or the read is refused.
    fn fetch<M: RingMem>(&self, mem: &M, base: u64) -> Option<Entry> {
        #[cfg(not(feature = "plant_ring_unmasked"))]
        let sslot = self.sq_head & self.sq_entries().saturating_sub(1);
        #[cfg(feature = "plant_ring_unmasked")]
        let sslot = self.sq_head;
        let Some(s_addr) = slot_addr(base, self.sq_base(), sslot, SQE_BYTES) else { return None };
        let mut sqe = [0u8; SQE_BYTES as usize];
        if !mem.read(s_addr, &mut sqe) {
            return None;
        }
        let selector_flags = le_at(&sqe, 8);
        let cslot = self.cq_tail & self.cq_entries().saturating_sub(1);
        let Some(c_addr) = slot_addr(base, self.cq_base(), cslot, CQE_BYTES) else { return None };
        Some(Entry {
            user_data: le_at(&sqe, 0),
            flags: selector_flags >> 32,
            c_addr,
            call: Call {
                selector: (selector_flags & 0xFFFF_FFFF) as u32,
                cptr: le_at(&sqe, 16),
                depth: le_at(&sqe, 24),
                args: [le_at(&sqe, 32), le_at(&sqe, 40), le_at(&sqe, 48), le_at(&sqe, 56)],
            },
        })
    }

    /// Decide, in order, what becomes of `e`: a status without serving (unknown flags, a cancelled chain, a selector no ring may carry), else light or heavy by the server's classification.
    fn route<S: Server>(&self, srv: &S, e: &Entry) -> Route {
        if e.flags & !FLAGS_KNOWN != 0 {
            Route::Done(INVALID, 0)
        } else if self.cancelling && !cfg!(feature = "plant_ring_link_ignored") {
            Route::Done(CANCELED, 0)
        } else if !srv.ringable(e.call.selector) && !cfg!(feature = "plant_ring_ineligible_ok") {
            Route::Done(NOT_RINGABLE, 0)
        } else if srv.heavy(e.call.selector) && !cfg!(feature = "plant_ring_heavy_as_light") {
            Route::Heavy
        } else {
            Route::Light
        }
    }

    /// The probe: the completion slot holds [`IN_FLIGHT`] before the call is served.
    fn probe<M: RingMem>(&self, mem: &mut M, e: &Entry) -> bool {
        let mut cqe = [0u8; CQE_BYTES as usize];
        put_at(&mut cqe, 0, e.user_data);
        put_at(&mut cqe, 8, IN_FLIGHT);
        put_at(&mut cqe, 24, self.sq_head);
        mem.write(e.c_addr, &cqe)
    }

    /// Post the completion, THEN advance both counters together; the chain state follows the status (a failing `LINK` entry cancels the rest of its chain, an entry without `LINK` ends it).
    /// A refused write kills the ring (`faulted`) and answers `false`.
    fn post<M: RingMem>(&mut self, mem: &mut M, e: &Entry, status: u64, value: u64) -> bool {
        self.cancelling = e.flags & FLAG_LINK != 0 && (status != OK || self.cancelling);
        let mut cqe = [0u8; CQE_BYTES as usize];
        put_at(&mut cqe, 0, e.user_data);
        put_at(&mut cqe, 8, status);
        put_at(&mut cqe, 16, value);
        put_at(&mut cqe, 24, self.sq_head);
        #[cfg(not(feature = "plant_ring_lost_completion"))]
        if !mem.write(e.c_addr, &cqe) {
            self.faulted = true;
            return false;
        }
        self.sq_head = self.sq_head.wrapping_add(1);
        self.cq_tail = self.cq_tail.wrapping_add(1);
        true
    }
}

/// What one step of a light pass did.
enum Light {
    /// An entry was consumed; go on.
    Served,
    /// The pass ends here (queue full, or the next entry is heavy, or the plant's tail check).
    Halt,
    /// A read or write was refused: the call answers `INVALID`.
    Fail,
}

/// The state one `enter` carries between its passes.
struct Pass {
    /// Submissions the call may still serve (its budget).
    left: u64,
    consumed: u64,
    /// Completions outstanding (posted and not yet reaped by the user).
    #[cfg_attr(feature = "plant_ring_cq_overwrite", allow(dead_code))]
    cq_used: u64,
    stopped_full: bool,
    /// The heavy entry a pass stopped at.
    heavy: Option<Entry>,
}

/// One submission, read once and decoded, with the completion slot it will be answered in.
#[derive(Clone, Copy)]
struct Entry {
    user_data: u64,
    flags: u64,
    c_addr: u64,
    call: Call,
}

/// What becomes of a submission.
#[derive(Clone, Copy)]
enum Route {
    /// Answered without serving.
    Done(u64, u64),
    /// Served by [`Server::serve_light`], inside the loop.
    Light,
    /// Served by [`Server::serve_heavy`], once per call, outside the loop.
    Heavy,
}
