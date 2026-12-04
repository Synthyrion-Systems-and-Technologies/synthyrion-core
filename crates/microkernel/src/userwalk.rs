// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 (3/n): the caller's memory, reached by WALKING ITS PAGE TABLES.** The kernel gate (`gate.rs`) reads and writes a ring-3 caller's memory only through [`UserMem`]. This is the
//! implementation the machine uses: [`UserSpace`] walks the caller's four-level x86-64 tables (from its CR3) in physical memory ([`PhysMem`], the one trait the arch layer implements with
//! its own `unsafe`), and answers `false` unless EVERY page of the range is mapped, PRESENT, USER at every level (the hardware ANDs the U/S bit down the walk, and so does this) and, for a write,
//! WRITABLE at every level. A pointer into the kernel, into an unmapped hole, into a supervisor-only page or past the canonical lower half is refused, and a refused call transfers NOTHING:
//! every page is validated before the first byte moves.
//!
//! Bounded by construction: four table reads per page, at most [`MAX_USER_COPY`] bytes (so at most 257 pages) per call; no recursion, no allocation.
//!
//! Planted faults (never shipped; each turns the host tests RED): `plant_userwalk_skip` accepts every range without walking (a kernel pointer is accepted);
//! `plant_userwalk_ignore_user_bit` walks but does not require the USER bit.
use super::gate::UserMem;

/// The physical memory the walk reads and the transfer touches. The arch layer implements it over the machine's physical window; a model implements it for the host tests.
pub trait PhysMem {
    /// One aligned 64-bit page-table entry at physical address `pa`; `None` if `pa` is not memory this window can reach.
    fn read_u64(&self, pa: u64) -> Option<u64>;
    /// Copy `out.len()` bytes from physical `pa`; `false` (nothing copied) if any byte is unreachable.
    fn read(&self, pa: u64, out: &mut [u8]) -> bool;
    /// Copy `data` to physical `pa`; `false` (nothing written) if any byte is unreachable.
    fn write(&mut self, pa: u64, data: &[u8]) -> bool;
    /// **A second window onto `[lo, lo + len)`, for the capability authority's epoch table** (EPOCHS-WIRE-1). A window that is a STATELESS VIEW of physical memory (the arch layers' region
    /// windows) returns a copy of itself: both views reach the same words, so the frames the kernel reserved for the epoch table are read and written through this one. A window that
    /// owns its buffer (the model arena's [`crate::ModelRam`]) cannot alias, so it returns a separate zeroed buffer over just that range (a MIRROR: it exists only in model-arena
    /// images). The default is `None`: a test's `Ram`, which keeps the authority's table in its own emulation. `None` on a machine build means the epoch table has no memory: every mint
    /// is then refused (fail closed).
    fn sub_window(&self, _lo: u64, _len: u64) -> Option<alloc::boxed::Box<dyn PhysMem>> {
        None
    }
}

/// The most bytes one gate access may touch (the records the gate reads and writes are tens of bytes; a bigger request is a caller's mistake or an attack on the walk's bound).
pub const MAX_USER_COPY: usize = 1 << 20;

const PRESENT: u64 = 1 << 0;
const WRITABLE: u64 = 1 << 1;
const USER: u64 = 1 << 2;
const HUGE: u64 = 1 << 7;
/// Physical-address bits of an entry (bits 51:12); the architectural maximum, so a stray high bit never becomes part of an address.
const ADDR_MASK: u64 = 0x000F_FFFF_FFFF_F000;
const PAGE: u64 = 4096;

/// A caller's address space: the physical address of its PML4 and the memory the tables live in.
pub struct UserSpace<'a, M: PhysMem> {
    /// CR3 (the PML4's physical address; the low 12 bits, PCID and flags, are ignored).
    pub cr3: u64,
    /// The physical memory.
    pub mem: &'a mut M,
}

/// **The kernel lock a memory window is built under (ARC-KERN-031 section 6b).** `UserSpace::read` and `write` walk the caller's tables and THEN copy. On one CPU nothing can change the
/// tables between the two. On two CPUs another CPU's kernel entry can unmap the page, or give its frame to someone else, between the walk and the copy, and the copy then reads or writes a frame
/// the caller no longer owns. The rule that closes it: a kernel entry takes this lock FIRST, and the window exists only while the lock is held, so the walk, the copy and any record write of one
/// entry run with every other entry excluded (an unmap is itself a kernel entry and takes the same lock).
///
/// The types carry the rule: [`WindowHeld::window`] is the way the boot image builds a [`UserSpace`], it needs the held lock, and the window it returns borrows the held lock, so the borrow
/// checker refuses a window that outlives the lock. `tests/gate_window_lock.rs` shows the interleaving (RED without the lock) and pins the boot image's call sites.
pub struct WindowLock {
    lock: synthyrion_smp::lock::TicketLock,
}

impl WindowLock {
    /// An open lock.
    pub const fn new() -> Self {
        WindowLock { lock: synthyrion_smp::lock::TicketLock::new() }
    }

    /// Take the lock; waits (first come, first served) while another kernel entry holds it. The lock is released when the returned value is dropped.
    pub fn enter(&self) -> WindowHeld<'_> {
        self.lock.lock();
        WindowHeld { lock: &self.lock }
    }

    /// Take the lock only if it is free right now (`None` = another kernel entry holds it). For a caller that must not wait.
    pub fn try_enter(&self) -> Option<WindowHeld<'_>> {
        self.lock.try_lock().map(|_| WindowHeld { lock: &self.lock })
    }
}

impl Default for WindowLock {
    fn default() -> Self {
        Self::new()
    }
}

/// Proof that the window lock is held by this kernel entry. Dropping it releases the lock.
pub struct WindowHeld<'l> {
    lock: &'l synthyrion_smp::lock::TicketLock,
}

impl WindowHeld<'_> {
    /// The caller's memory window, valid only while this lock is held (the returned borrow ends before the lock can be released).
    pub fn window<'g, M: PhysMem>(&'g self, cr3: u64, mem: &'g mut M) -> UserSpace<'g, M> {
        UserSpace { cr3, mem }
    }
}

impl Drop for WindowHeld<'_> {
    fn drop(&mut self) {
        self.lock.unlock();
    }
}

/// The physical address `vaddr` translates to for a USER access (a write when `write`), or `None`. Walks PML4 -> PDPT -> PD -> PT, honouring 1 GiB and 2 MiB leaves.
fn translate<M: PhysMem>(mem: &M, cr3: u64, vaddr: u64, write: bool) -> Option<u64> {
    // Canonical lower half only: bits 63:47 must all be zero. A kernel (upper-half) pointer, or a non-canonical one, is refused before any table is read.
    if vaddr >> 47 != 0 {
        return None;
    }
    let idx = [(vaddr >> 39) & 0x1FF, (vaddr >> 30) & 0x1FF, (vaddr >> 21) & 0x1FF, (vaddr >> 12) & 0x1FF];
    let mut table = cr3 & ADDR_MASK;
    for (level, i) in idx.iter().enumerate() {
        let e = mem.read_u64(table.checked_add(i * 8)?)?;
        if e & PRESENT == 0 {
            return None;
        }
        #[cfg(not(feature = "plant_userwalk_ignore_user_bit"))]
        if e & USER == 0 {
            return None;
        }
        if write && e & WRITABLE == 0 {
            return None;
        }
        let leaf = level == 3 || (level > 0 && level < 3 && e & HUGE != 0);
        if level == 0 && e & HUGE != 0 {
            return None; // a PS bit in a PML4 entry is reserved: refuse
        }
        if leaf {
            let (size_mask, base) = match level {
                1 => ((1u64 << 30) - 1, e & ADDR_MASK & !((1u64 << 30) - 1)),
                2 => ((1u64 << 21) - 1, e & ADDR_MASK & !((1u64 << 21) - 1)),
                _ => (PAGE - 1, e & ADDR_MASK),
            };
            return base.checked_add(vaddr & size_mask);
        }
        table = e & ADDR_MASK;
    }
    None
}

impl<M: PhysMem> UserSpace<'_, M> {
    /// Validate that `[addr, addr + len)` is wholly accessible and call `each(phys, chunk_len, offset_in_range)` per page-bounded chunk. `false` (and `each` never called) otherwise.
    fn pages(&self, addr: u64, len: usize, write: bool, mut each: impl FnMut(u64, usize, usize)) -> bool {
        #[cfg(feature = "plant_userwalk_skip")]
        {
            // the plant: no walk at all -- the virtual address is used as the physical address (a kernel pointer is accepted AND used)
            let _ = write;
            let mut done = 0usize;
            while done < len.min(MAX_USER_COPY) {
                let va = addr.wrapping_add(done as u64);
                let n = ((PAGE - (va & (PAGE - 1))) as usize).min(len - done);
                each(va, n, done);
                done += n;
            }
            return true;
        }
        #[cfg(not(feature = "plant_userwalk_skip"))]
        {
            if len > MAX_USER_COPY || addr.checked_add(len as u64).is_none() {
                return false;
            }
            // first pass: every page must translate; nothing moves until all of them do
            let mut done = 0usize;
            while done < len {
                let va = addr + done as u64;
                let in_page = (PAGE - (va & (PAGE - 1))) as usize;
                let n = in_page.min(len - done);
                if translate(&*self.mem, self.cr3, va, write).is_none() {
                    return false;
                }
                done += n;
            }
            // second pass: the same walk, now moving data
            let mut done = 0usize;
            while done < len {
                let va = addr + done as u64;
                let in_page = (PAGE - (va & (PAGE - 1))) as usize;
                let n = in_page.min(len - done);
                let Some(pa) = translate(&*self.mem, self.cr3, va, write) else { return false };
                each(pa, n, done);
                done += n;
            }
            true
        }
    }
}

impl<M: PhysMem> UserMem for UserSpace<'_, M> {
    fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        let mut ok = true;
        let len = out.len();
        // collect the chunks first: `pages` borrows `self` immutably, the copies below need `out` mutably
        let mut chunks: [(u64, usize, usize); 257] = [(0, 0, 0); 257];
        let mut count = 0usize;
        if !self.pages(addr, len, false, |pa, n, off| {
            if count < chunks.len() {
                chunks[count] = (pa, n, off);
                count += 1;
            } else {
                ok = false;
            }
        }) {
            return false;
        }
        if !ok {
            return false;
        }
        for &(pa, n, off) in &chunks[..count] {
            if !self.mem.read(pa, &mut out[off..off + n]) {
                return false;
            }
        }
        true
    }

    fn write(&mut self, addr: u64, data: &[u8]) -> bool {
        let mut ok = true;
        let mut chunks: [(u64, usize, usize); 257] = [(0, 0, 0); 257];
        let mut count = 0usize;
        if !self.pages(addr, data.len(), true, |pa, n, off| {
            if count < chunks.len() {
                chunks[count] = (pa, n, off);
                count += 1;
            } else {
                ok = false;
            }
        }) {
            return false;
        }
        if !ok {
            return false;
        }
        for &(pa, n, off) in &chunks[..count] {
            if !self.mem.write(pa, &data[off..off + n]) {
                return false;
            }
        }
        true
    }
}
