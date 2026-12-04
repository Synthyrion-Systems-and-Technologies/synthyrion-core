// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ASYNC-RING unit 2: the kernel's submission/completion ring object, `ring_create` and `ring_enter`** (owner ruling L5-PREFREEZE-1, 2026-10-22).
//! Design: `docs/kernel/SYNTHYRION_ASYNC_RING_2026-10-22.md`. The decisions (indices, budget, LINK chains, consumed-iff-completed) are `synthyrion_ring`'s, tested alone; this file is the adapter that
//! makes them the kernel's:
//!
//! * a ring is a kernel OBJECT made from an untyped region by `RetypeKind::Ring` (charged ONE frame, like every small object), named by a `Memory` capability with READ | WRITE; it is
//!   BOUND to the task that created it, and `ring_enter` by any other task is `DENIED` even if the capability was copied to it;
//! * the ring MEMORY (header, submission queue, completion queue) is supplied by the owner at `ring_create` (design amendment D1 of the design document: the owner already holds the memory, so
//!   the kernel neither maps nor owns it): it is probed at creation by writing it and reading the header back, and every later access goes through `UserMem`, which answers `false`
//!   for any byte the owner no longer holds, so an unmapped ring is `INVALID`, never a fault;
//! * each submission is served by [`Kernel::serve`], the SAME per-selector function the trap path uses, as the ring's owner. A ring can therefore grant nothing a trap could not, and there is
//!   one copy of every call's logic. [`ring_ok`] is the set of selectors a ring may carry: wired selectors that always return to the caller.
use super::*;
use crate::cspace::SlotRetypeError;
use crate::gate::{GateCall, GateReturn, UserMem};
use synthyrion_caps::{ObjKind, Rights};
use synthyrion_ring::{Call, Ring, RingMem, Server};
use core::cell::RefCell;

/// `ring_create`'s selector.
pub const RING_CREATE: u32 = 120;
/// `ring_enter`'s selector.
pub const RING_ENTER: u32 = 121;

/// The selectors a ring may carry: every WIRED selector whose answer always returns to the caller. NOT eligible: `yield` (0, resumes at the back of the queue), `exit` (6, retires the caller),
/// `call` (34, blocks the caller for the reply), `ioport_in` / `ioport_out` (111, 112: an allowed access is performed by the arch layer, `After::Port`, which a ring entry has no way to carry) and the two ring selectors themselves (a ring never opens or enters a ring). `tests/ring.rs` pins this against [`crate::WIRED`]: a selector
/// whose handler can return anything but `After::Return` and that is not listed here convicts, and so does a wired selector missing from both lists.
pub fn ring_ok(selector: u32) -> bool {
    #[cfg(feature = "plant_ring_ok_all")]
    {
        return true; // the plant: every selector is ring-eligible, so a ring can block, yield or retire its owner
    }
    #[cfg(not(feature = "plant_ring_ok_all"))]
    {
        // F29 ring enter: ONE counted pass over WIRED (at most WIRED_LEN = 110 selectors, pinned to the table's length by a build assertion in gate.rs), an explicit loop instead of the closure
        // scan `contains` hides, so the WCET analysis can bound it by a named capacity.
        let mut wired = false;
        for &s in crate::WIRED.iter() {
            if s == selector {
                wired = true;
                break;
            }
        }
        wired && !matches!(selector, 0 | 6 | 34 | 111 | 112 | RING_CREATE | RING_ENTER)
    }
}

/// The most ring objects a kernel holds (enforced at creation: the host object-memory emulation is sized from it, `objmem::EMU_WORDS`).
pub(crate) const MAX_RINGS: usize = 256;
/// **A ring object's state lives in ITS OWN FRAME** (F6F7 Ring unit, as a notification's does): five words at the start of the frame it was charged. The kernel heap holds only the
/// `KernelO::rings` index entry (ring object id -> model address of that frame). The owner is stored plus one (0 = unbound; a ring made by a plain `retype` is never bound and
/// `ring_enter` on it is `INVALID`).
pub(crate) const RING_WORD_COUNT: usize = 5;
const RW_OWNER: u64 = 0;
const RW_ADDR_OFFSET: u64 = 8;
/// Three words: the packed geometry and flags, the consumed count, the posted count (`synthyrion_ring::Ring::parts`).
const RW_RING: u64 = 16;
/// The words a ring occupies at the start of its frame (written when it is made, zeroed when it is destroyed).
const RING_WORDS: [u64; RING_WORD_COUNT] = [RW_OWNER, RW_ADDR_OFFSET, RW_RING, RW_RING + 8, RW_RING + 16];

/// `UserMem` seen as `RingMem`, through a `RefCell` so the same borrow can be shared with the serving adapter (the two are never used at the same time; a double borrow is refused, never a panic).
struct MemRef<'a, 'b>(&'a RefCell<&'b mut dyn UserMem>);

impl RingMem for MemRef<'_, '_> {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        match self.0.try_borrow() {
            Ok(g) => g.read(addr, out),
            Err(_) => false,
        }
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        match self.0.try_borrow_mut() {
            Ok(mut g) => g.write(addr, data),
            Err(_) => false,
        }
    }
}

/// `UserMem` as `RingMem`, directly (used where the ring memory is touched alone, at creation).
struct Direct<'a, 'b>(&'a mut (dyn UserMem + 'b));

impl RingMem for Direct<'_, '_> {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        self.0.read(addr, out)
    }
    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        self.0.write(addr, data)
    }
}

/// The per-selector function as the ring's `Server`: one submission becomes one `GateCall` served by [`Kernel::serve`].
struct Serving<'a, 'b, 'c> {
    k: &'a mut Kernel,
    caller: u64,
    cell: &'b RefCell<&'c mut dyn UserMem>,
}

impl Serving<'_, '_, '_> {
    /// The task every ring entry is served as: the ring's owner. (The plant serves them as ANOTHER task, the wrong CSpace.)
    fn who(&self) -> u64 {
        #[cfg(feature = "plant_ring_wrong_caller")]
        return self.caller.wrapping_add(1);
        #[cfg(not(feature = "plant_ring_wrong_caller"))]
        self.caller
    }
}

/// One submission as the trap path's call.
fn gate_call(call: &Call) -> GateCall {
    GateCall { selector: u64::from(call.selector), cptr: call.cptr, depth: call.depth, args: call.args }
}

/// **RING-ONE-HEAVY-1.** `serve_light` and `serve_heavy` are the two halves of [`Kernel::serve`] (`gate.rs`): the ring hands each submission to the half its selector belongs to
/// ([`crate::gate::selector_is_heavy`]), the light half in its counted loop and the heavy half once per call outside it.
impl Server for Serving<'_, '_, '_> {
    fn ringable(&self, selector: u32) -> bool {
        ring_ok(selector)
    }
    fn heavy(&self, selector: u32) -> bool {
        crate::gate::selector_is_heavy(u64::from(selector))
    }
    fn serve_light(&mut self, call: &Call) -> (u64, u64) {
        let gc = gate_call(call);
        let who = self.who();
        let Ok(mut g) = self.cell.try_borrow_mut() else { return (crate::gate::st::INVALID, 0) };
        let r = self.k.serve_light(who, gc, &mut **g);
        (r.status, r.value)
    }
    fn serve_heavy(&mut self, call: &Call) -> (u64, u64) {
        let gc = gate_call(call);
        let who = self.who();
        let Ok(mut g) = self.cell.try_borrow_mut() else { return (crate::gate::st::INVALID, 0) };
        let r = self.k.serve_heavy(who, gc, &mut **g);
        (r.status, r.value)
    }
}

fn ret(status: u64, value: u64) -> GateReturn {
    GateReturn { status, value, after: crate::gate::After::Return }
}

impl Kernel {
    /// How many ring objects exist (test and diagnostics: a destroyed ring leaves no row).
    pub fn ring_object_count(&self) -> usize {
        self.o.rings.len()
    }

    /// Room for one more ring object (`false`: the kernel already holds [`MAX_RINGS`]).
    pub(crate) fn ring_room(&self) -> bool {
        self.o.rings.len() < MAX_RINGS
    }

    /// Write a new ring object's five words into `frame`. `false` (every word it wrote is zeroed again) when the memory refused one, or when `owner` is the one task id that cannot be stored.
    pub(crate) fn ring_state_write(&mut self, frame: u64, owner: Option<u64>, base: u64, ring: &Ring) -> bool {
        let owner_word = match owner {
            None => 0,
            Some(t) => match t.checked_add(1) {
                Some(w) => w,
                None => return false,
            },
        };
        let p = ring.parts();
        let words = [owner_word, base, p[0], p[1], p[2]];
        let mut ok = true;
        for (off, w) in RING_WORDS.iter().zip(words.iter()) {
            ok = ok && self.obj_set_word_ok(frame, *off, *w);
        }
        if !ok {
            self.ring_scrub(frame);
        }
        ok
    }

    /// Zero a ring object's five words (when it is destroyed, or a creation is undone): no stale state is left in a freed frame.
    pub(crate) fn ring_scrub(&mut self, frame: u64) {
        for off in RING_WORDS.iter() {
            self.obj_set_word(frame, *off, 0);
        }
    }

    /// Ring object `oid`'s state read from its frame: `(frame, owner, base, ring)`; `None` for no such ring or a frame whose ring words no ring could have produced (counted as a fault).
    fn ring_load(&mut self, oid: u64) -> Option<(u64, Option<u64>, u64, Ring)> {
        let frame = *self.o.rings.get(&oid)?;
        let owner = self.obj_word(frame, RW_OWNER).checked_sub(1);
        let base = self.obj_word(frame, RW_ADDR_OFFSET);
        let parts = [self.obj_word(frame, RW_RING), self.obj_word(frame, RW_RING + 8), self.obj_word(frame, RW_RING + 16)];
        match Ring::from_parts(parts) {
            Some(r) => Some((frame, owner, base, r)),
            None => {
                self.obj_fault();
                None
            }
        }
    }

    /// Whether any ring is bound to task `id` (a test hook: only `taskstate_hooks` asks).
    #[cfg(test)]
    pub(crate) fn ring_owned_by(&self, id: u64) -> bool {
        let want = id.checked_add(1);
        self.o.rings.values().any(|&f| want.is_some() && Some(self.obj_peek_word(f, RW_OWNER)) == want)
    }

    /// Unbind every ring bound to task `id` (it is retiring): an unbound ring refuses `ring_enter` (INVALID), exactly as a ring made by a plain retype.
    pub(crate) fn ring_unbind_owner(&mut self, id: u64) {
        let Some(want) = id.checked_add(1) else { return };
        let mut cur = 0u64;
        // F29-HEAL 2b-iii part B (U3): a COUNTED pass, at most MAX_RINGS rings exist, one `first_from` search per ring (the cursor is the last key plus one).
        for _ in 0..MAX_RINGS {
            let Some((k, f)) = self.o.rings.first_from(cur) else { break };
            if self.obj_word(f, RW_OWNER) == want {
                self.obj_set_word(f, RW_OWNER, 0);
                // PLANT (`plant_ring_unbind_stops_after_one`): only the first ring of the retired task is released.
                if cfg!(feature = "plant_ring_unbind_stops_after_one") {
                    break;
                }
            }
            cur = match k.checked_add(1) {
                Some(n) => n,
                None => break,
            };
        }
    }

    /// Resolve `cptr` at `depth` in `caller`'s CSpace to a capability of `kind` holding `need`: `(object, rights)`, or the gate's refusal.
    fn ring_cap(&self, caller: u64, cptr: u64, depth: u64, kind: ObjKind, need: Rights) -> Result<u64, GateReturn> {
        if depth == 0 || depth > 64 {
            return Err(ret(crate::gate::st::INVALID, 0));
        }
        match self.cs_cap(caller, cptr, depth as u8) {
            Ok((got, object, rights, _)) if got == kind && rights.contains(need) => Ok(object),
            Ok(_) => Err(ret(crate::gate::st::DENIED, 0)),
            Err(e) => Err(ret(crate::gate::lookup_status(e), 0)),
        }
    }

    /// **`ring_create`** (selector 120). `cptr`/`depth` name an untyped region capability with WRITE; `args` = `geometry` (`sq_bits | cq_bits << 8`), `base` (the ring memory the CALLER supplies,
    /// 4096-aligned), `dest_cptr` (a CNode capability with WRITE in the caller's CSpace) and `dest_index` (the empty slot that receives the ring capability).
    /// Atomic: the memory is probed first (zero-filled, header written and read back), then the object is made; any refusal creates nothing.
    pub(crate) fn ring_create_call(&mut self, caller: u64, call: &GateCall, mem: &mut dyn UserMem) -> GateReturn {
        use crate::gate::st;
        let depth = call.depth;
        if depth == 0 || depth > 64 {
            return ret(st::INVALID, 0);
        }
        let [geometry, base, dest_cptr, dest_index] = call.args;
        let (sq_bits, cq_bits) = ((geometry & 0xFF) as u8, ((geometry >> 8) & 0xFF) as u8);
        if geometry >> 16 != 0 || base == 0 || base & 0xFFF != 0 {
            return ret(st::INVALID, 0);
        }
        let Ok(shape) = Ring::new(sq_bits, cq_bits) else { return ret(st::INVALID, 0) };
        if base.checked_add(shape.total_bytes()).is_none() {
            return ret(st::INVALID, 0);
        }
        let Ok(dest_index) = usize::try_from(dest_index) else { return ret(st::INVALID, 0) };
        // 1. the untyped must be genuine BEFORE the caller's memory is touched (a refused call must not write); cs_retype re-checks it atomically below.
        if let Err(r) = self.ring_cap(caller, call.cptr, depth, ObjKind::Memory, Rights::WRITE) {
            return r;
        }
        // 2. probe and clear the ring memory a page at a time, then write the header and read its magic back.
        let zeros = [0u8; 4096];
        let mut off = 0u64;
        while off < shape.total_bytes() {
            let n = (shape.total_bytes() - off).min(4096) as usize;
            let Some(chunk) = zeros.get(..n) else { return ret(st::INVALID, 0) };
            if !mem.write(base + off, chunk) {
                return ret(st::INVALID, 0);
            }
            off += 4096;
        }
        {
            let mut m = Direct(&mut *mem);
            if !shape.init_header(&mut m, base) {
                return ret(st::INVALID, 0);
            }
        }
        let mut magic = [0u8; 8];
        if !mem.read(base, &mut magic) || u64::from_le_bytes(magic) != synthyrion_ring::MAGIC {
            return ret(st::INVALID, 0);
        }
        // 3. the object: charged to the untyped and installed in the named slot; the object is bound to the caller by the retype itself (see `Kernel::ring_bind_next`).
        self.o.ring_bind_next = Some((caller, base));
        let r = self.cs_retype(caller, (call.cptr, depth as u8), RetypeKind::Ring { sq_bits, cq_bits }, 1, (dest_cptr, depth as u8), dest_index);
        self.o.ring_bind_next = None;
        match r {
            Ok(()) => ret(st::OK, 0),
            Err(SlotRetypeError::Cs(e)) => ret(crate::gate::lookup_status(e), 0),
            Err(SlotRetypeError::Obj(ObjError::Denied)) => ret(st::DENIED, 0),
            Err(SlotRetypeError::Obj(ObjError::Exhausted)) => ret(st::EXHAUSTED, 0),
            Err(SlotRetypeError::Obj(_)) => ret(st::INVALID, 0),
        }
    }

    /// **`ring_enter`** (selector 121). `cptr`/`depth` name the ring capability (Memory, WRITE); `args[0]` = how many submissions the caller wants served. See `synthyrion_ring::Ring::enter`.
    pub(crate) fn ring_enter_call(&mut self, caller: u64, call: &GateCall, mem: &mut dyn UserMem) -> GateReturn {
        use crate::gate::st;
        let oid = match self.ring_cap(caller, call.cptr, call.depth, ObjKind::Memory, Rights::WRITE) {
            Ok(o) => o,
            Err(r) => return r,
        };
        // Take the ring OUT of the table while it runs: a submission that deletes the ring's own capability destroys the object (the table row goes with it) and must not be resurrected.
        let Some((frame, owner, base, mut ring)) = self.ring_load(oid) else { return ret(st::INVALID, 0) };
        #[cfg(not(feature = "plant_ring_wrong_owner"))]
        let owner_ok = owner == Some(caller);
        #[cfg(feature = "plant_ring_wrong_owner")]
        let owner_ok = owner.is_some(); // the plant: any task may enter a bound ring
        if !owner_ok {
            return ret(if owner.is_none() { st::INVALID } else { st::DENIED }, 0);
        }
        let entered = {
            let cell = RefCell::new(mem);
            let mut ma = MemRef(&cell);
            let mut sa = Serving { k: &mut *self, caller, cell: &cell };
            ring.enter(&mut ma, &mut sa, base, call.args[0])
        };
        // a submission that deleted the ring's own capability destroyed the object (its words were zeroed and its index entry removed): the cursors must not be written back into a frame it no longer owns
        if self.object_alive(oid) {
            let p = ring.parts();
            for (off, w) in [(RW_RING, p[0]), (RW_RING + 8, p[1]), (RW_RING + 16, p[2])] {
                self.obj_set_word(frame, off, w);
            }
        }
        ret(entered.status, entered.value())
    }
}
