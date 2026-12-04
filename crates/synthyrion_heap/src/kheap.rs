// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **THE KERNEL HEAP CORE — a FREEING allocator over integer offsets, with its metadata held as bytes.**
//!
//! Lane KERNEL9, 2026-09-13. Written for `boot_legacy/kernel_legacy`, whose `#[global_allocator]` until this
//! date was a bump pointer with a no-op `dealloc` over a fixed 16 MiB region: every allocation was
//! permanent, ring-3 pins exhausted it at T1.13 until `e644bfb3b`, and any boot that ran long enough would
//! exhaust it. The pointer half (turning an offset into a `*mut u8`, the `GlobalAlloc` impl, the lock) stays
//! in the kernel; everything that DECIDES lives here, in safe Rust, where a host test can reach it.
//!
//! # Why this and not [`crate::FreeList`]
//!
//! `FreeList` is the right shape for the boot self-test it serves and the wrong one for a kernel heap, for
//! three measured reasons: `free(offset, len)` trusts its caller (a double free inserts an overlapping free
//! block, and two later allocations are handed the same bytes); a free into a full list DROPS the record (a
//! silent leak); and 64 tracked regions is exhausted by ordinary fragmentation. It is not changed — its own
//! consumers and proofs still hold — and this module is added beside it rather than as a second crate.
//!
//! # The design
//!
//! The region is cut into [`PAGE`]-byte pages. Every page has one fixed [`RECORD`]-byte record, and the
//! records plus a [`HEADER`] are the ENTIRE metadata: bounded by the region size, known before the first
//! allocation ([`meta_bytes_for`]), and never allocated from the heap it describes. The caller hands them in
//! as a `&mut [u8]` (the kernel passes the region's own first pages, which [`KHeap::format`] marks reserved).
//!
//! * **Small requests** (`max(size, align, 16)` rounded to a power of two, up to [`MAX_SLAB`]) come from
//!   SIZE-CLASS pages: a page of equal slots with a 256-bit occupancy bitmap in its record. Pages of a class
//!   with a free slot are on a doubly linked per-class list (links are page indices in the records), so an
//!   allocation is O(1). A page whose last slot is freed goes back to the page pool.
//! * **Large requests** take a RUN of whole pages, first fit from a low-water hint, aligned by page stride
//!   when `align > PAGE`. Coalescing is structural: free pages are simply free records, so neighbours are
//!   contiguous the moment they are freed.
//! * **Alignment is a property of placement, not a computation that can be got wrong**: a slot of `2^k`
//!   bytes sits at an offset multiple of `2^k` (pages are multiples of 4,096 and slots subdivide them evenly),
//!   and a run starts on a page whose index is a multiple of `align / PAGE`. So the returned OFFSET is always
//!   a multiple of `align`; a caller whose region base is itself aligned (the kernel's is 4 MiB) gets
//!   aligned ADDRESSES.
//!
//! # Every failure is a value, every refusal leaves the metadata untouched
//!
//! Nothing here panics on any input the caller or a corrupted metadata byte can produce: header geometry is
//! validated once ([`KHeap::attach`]), every page index read OUT of metadata (a list link, a run length, a
//! class) is range-checked before use, and a free is validated in full before the first byte of metadata is
//! written. [`HeapError`] names each case; [`HeapError::name`] gives a stable log word.
//!
//! * [`HeapError::DoubleFree`] — the offset is the start of a slot or run that is NOT LIVE, or lies in a free
//!   page. Also what a free of an address never handed out produces; the two are one state here.
//! * [`HeapError::FreeMisaligned`] — an interior pointer into a live allocation.
//! * [`HeapError::LayoutMismatch`] — live, but the size/alignment presented implies a different shape.
//! * [`HeapError::FreeOutsideRegion`] / [`HeapError::FreeOfMetadata`].
//!
//! # What this does NOT detect, said plainly
//!
//! A double free AFTER the same bytes were re-issued to a new allocation of the identical shape is
//! indistinguishable from a legitimate free of that new allocation: `GlobalAlloc::dealloc` carries no tag, and
//! no allocator without per-allocation generations can tell them apart. Nor does it detect a caller writing
//! past the end of its own allocation (that is bounds checking, not allocation).
#![forbid(unsafe_code)]

/// Page size: the unit of a run and of a size-class page.
pub const PAGE: usize = 4096;
/// Bytes of metadata per page.
pub const RECORD: usize = 48;
/// Bytes of metadata before the first record.
pub const HEADER: usize = 128;
/// The largest request served from a size-class page. Anything bigger is a page run.
pub const MAX_SLAB: usize = 2048;
/// Number of size classes: 16, 32, 64, 128, 256, 512, 1024, 2048 bytes.
pub const CLASSES: usize = 8;
/// The largest page count a region may have: page indices are `u16` in the list links, `0xFFFF` is "none".
pub const MAX_PAGES: usize = 0xFFFF;

const NIL: u16 = 0xFFFF;
const MIN_CLASS: usize = 16;
const MAGIC: u64 = u64::from_le_bytes(*b"SYNTKHP1");

const K_FREE: u8 = 0;
const K_META: u8 = 1;
const K_HEAD: u8 = 2;
const K_TAIL: u8 = 3;
const K_SLAB: u8 = 4;

const H_MAGIC: usize = 0;
const H_PAGES: usize = 8;
const H_META_PAGES: usize = 16;
const H_PARTIAL: usize = 24; // CLASSES x u16
const H_FREE_PAGES: usize = 40;
const H_LIVE_ALLOCS: usize = 48;
const H_LIVE_BYTES: usize = 56;
const H_HIGH_WATER: usize = 64;
const H_TOTAL_ALLOCS: usize = 72;
const H_TOTAL_FREES: usize = 80;
const H_FAILED: usize = 88;
const H_REFUSED: usize = 96;
const H_REQUESTED: usize = 104;
const H_HINT: usize = 112;

const R_KIND: usize = 0;
const R_CLASS: usize = 1;
const R_USED: usize = 2;
const R_RUN: usize = 4;
const R_NEXT: usize = 8;
const R_PREV: usize = 10;
const R_BITS: usize = 16;

/// Metadata bytes a region of `region_bytes` needs: the header plus one record per whole page. Saturates, so a region too
/// big to describe asks for more metadata than any slice can hold and `format` refuses it by name.
pub const fn meta_bytes_for(region_bytes: usize) -> usize {
    HEADER.saturating_add((region_bytes / PAGE).saturating_mul(RECORD))
}

/// Why an operation did not happen. Every variant carries what a log line needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapError {
    /// Size zero, or an alignment that is zero or not a power of two.
    BadLayout { size: usize, align: usize },
    /// Nothing free fits. `need` is the bytes the request consumes (its class, or its pages).
    Exhausted { size: usize, align: usize, need: usize },
    /// The metadata slice is shorter than [`meta_bytes_for`] the region.
    MetadataTooSmall { need: usize, have: usize },
    /// More pages than [`MAX_PAGES`].
    RegionTooLarge { pages: usize },
    /// The metadata would occupy the whole region.
    RegionTooSmall { pages: usize },
    /// [`KHeap::attach`] found no formatted heap (magic or geometry wrong).
    NotFormatted,
    /// A free of an offset at or beyond the region's end.
    FreeOutsideRegion { offset: usize },
    /// A free inside the reserved metadata pages.
    FreeOfMetadata { offset: usize },
    /// A free of an interior pointer into a live allocation.
    FreeMisaligned { offset: usize },
    /// A free of a slot or run that is not live (or of a free page).
    DoubleFree { offset: usize },
    /// A free of a live allocation with a layout implying a different shape. `held` = the bytes it holds.
    LayoutMismatch { offset: usize, size: usize, align: usize, held: usize },
    /// Metadata is internally inconsistent at `page`. Nothing was changed.
    Corrupt { page: usize },
}

impl HeapError {
    /// A stable lowercase name for a log line.
    pub fn name(&self) -> &'static str {
        match self {
            HeapError::BadLayout { .. } => "bad-layout",
            HeapError::Exhausted { .. } => "exhausted",
            HeapError::MetadataTooSmall { .. } => "metadata-too-small",
            HeapError::RegionTooLarge { .. } => "region-too-large",
            HeapError::RegionTooSmall { .. } => "region-too-small",
            HeapError::NotFormatted => "not-formatted",
            HeapError::FreeOutsideRegion { .. } => "free-outside-region",
            HeapError::FreeOfMetadata { .. } => "free-of-metadata",
            HeapError::FreeMisaligned { .. } => "free-misaligned",
            HeapError::DoubleFree { .. } => "double-free",
            HeapError::LayoutMismatch { .. } => "layout-mismatch",
            HeapError::Corrupt { .. } => "metadata-corrupt",
        }
    }
}

/// A snapshot of the counters the header keeps.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Whole pages in the region.
    pub pages: usize,
    /// Pages reserved for metadata.
    pub meta_pages: usize,
    /// Pages in no use at all.
    pub free_pages: usize,
    /// Allocations currently live.
    pub live_allocs: usize,
    /// Bytes live allocations CONSUME (their class, or their pages).
    pub live_bytes: usize,
    /// Bytes live allocations REQUESTED (sum of sizes). `live_bytes - requested_live_bytes` is internal
    /// fragmentation.
    pub requested_live_bytes: usize,
    /// The largest `live_bytes` ever reached.
    pub high_water_bytes: usize,
    /// Successful allocations, ever.
    pub total_allocs: u64,
    /// Successful frees, ever.
    pub total_frees: u64,
    /// Allocations refused, ever.
    pub failed_allocs: u64,
    /// Frees refused, ever.
    pub refused_frees: u64,
}

// ── HEAP-1 (2026-10-25): THE PROVEN STYLE ────────────────────────────────────────────────────────────
// Every function below is MEASURED panic-free by the kernel-math census (`synthyrion_kmath::census`, crate unit `synthyrion_heap`),
// not argued. What that costs, and why the code looks the way it does:
//   * No `m[i]`, no `m[a..b]`, no `copy_from_slice`: every byte of metadata is reached through `get` / `get_mut`, so an
//     index that is out of range is a `HeapError::Corrupt` VALUE, never a panic. After `format` / `attach` no access can be
//     out of range; the refusal path exists so that this does not rest on an argument the checker cannot read.
//   * No bare `+ - *` on a value that came out of the metadata or the caller: `checked_*` with a refusal, or `saturating_*`
//     where the saturated value is the right answer (an offset that saturates is past the end of the metadata, so the next
//     `get` refuses it; a counter that saturates is a diagnostic, not a decision).
//   * No closures (a closure is a separate function the checker cannot see the guard of), no `/` or `%` by a variable.
//   * Loops carry their variables unconstrained in the checker's encoding, so each loop body is safe for ANY value.

type R<T> = Result<T, HeapError>;

/// A page-index error with the page the offending byte belongs to.
const fn corrupt_at(o: usize) -> HeapError {
    HeapError::Corrupt { page: o.saturating_sub(HEADER) / RECORD }
}

// The geometry the code below relies on, stated once and checked at compile time.
const _: () = assert!(MIN_CLASS << (CLASSES - 1) == MAX_SLAB);
const _: () = assert!(MIN_CLASS.is_power_of_two() && PAGE.is_power_of_two());
const _: () = assert!(PAGE / MIN_CLASS == 256, "the smallest class has 256 slots: four 64-bit bitmap words");
const _: () = assert!(R_BITS + 32 <= RECORD, "the 256-bit bitmap fits the record");
const _: () = assert!(R_RUN + 4 <= R_NEXT && R_PREV + 2 <= R_BITS && R_USED + 2 <= R_RUN);
const _: () = assert!(H_HINT + 8 <= HEADER && H_PARTIAL + 2 * CLASSES <= H_FREE_PAGES);
const _: () = assert!(MAX_PAGES <= NIL as usize, "page indices 0..MAX_PAGES-1 stay below the NIL link");

/// What a request becomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Shape {
    Slab { class: usize, bytes: usize },
    Run { pages: usize, bytes: usize, stride: usize },
}

impl Shape {
    /// The bytes this shape consumes from the heap (exact: a run's byte count is computed once, with `checked_mul`, in `shape`).
    fn consumed(self) -> usize {
        match self {
            Shape::Slab { bytes, .. } => bytes,
            Shape::Run { bytes, .. } => bytes,
        }
    }
}

/// `(class, bytes)` for a request of `want` bytes, `1 <= want <= MAX_SLAB`: the smallest of 16, 32, .. 2048 that holds it.
const fn class_of(want: usize) -> (usize, usize) {
    if want <= 16 {
        (0, 16)
    } else if want <= 32 {
        (1, 32)
    } else if want <= 64 {
        (2, 64)
    } else if want <= 128 {
        (3, 128)
    } else if want <= 256 {
        (4, 256)
    } else if want <= 512 {
        (5, 512)
    } else if want <= 1024 {
        (6, 1024)
    } else {
        (7, 2048)
    }
}

/// The slot size of `class`, or `None` for a class that does not exist.
const fn class_bytes(class: usize) -> Option<usize> {
    if class >= CLASSES {
        None
    } else {
        Some(MIN_CLASS << class)
    }
}

fn shape(size: usize, align: usize) -> R<Shape> {
    if size == 0 || align == 0 || !align.is_power_of_two() {
        return Err(HeapError::BadLayout { size, align });
    }
    let want = size.max(align).max(MIN_CLASS);
    if want <= MAX_SLAB {
        let (class, bytes) = class_of(want);
        return Ok(Shape::Slab { class, bytes });
    }
    let pages = size.div_ceil(PAGE);
    // A request whose page count does not fit a byte count can never be served: refuse it, never saturate it into a smaller one.
    let Some(bytes) = pages.checked_mul(PAGE) else { return Err(HeapError::Exhausted { size, align, need: usize::MAX }) };
    let stride = if align > PAGE { align / PAGE } else { 1 };
    Ok(Shape::Run { pages, bytes, stride })
}

/// Byte offset of page `page`'s record. Saturates: a page index too big for the metadata gives an offset past its end.
const fn rec(page: usize) -> usize {
    HEADER.saturating_add(page.saturating_mul(RECORD))
}

/// Byte offset of `field` inside page `page`'s record.
const fn at(page: usize, field: usize) -> usize {
    rec(page).saturating_add(field)
}

/// Byte offset of class `class`'s partial-list head in the header.
const fn partial_at(class: usize) -> usize {
    H_PARTIAL.saturating_add(class.saturating_mul(2))
}

/// Byte offset of bitmap word `w` in page `p`'s record.
const fn bits_at(p: usize, w: usize) -> usize {
    at(p, R_BITS.saturating_add(w.saturating_mul(8)))
}

/// The first `x' >= x` that is a multiple of `stride` (a power of two), or `None` on overflow or a bad stride.
fn round_up(x: usize, stride: usize) -> Option<usize> {
    if stride == 0 || !stride.is_power_of_two() {
        return None;
    }
    let mask = stride - 1;
    match x.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

/// The bits of bitmap word `w` that name real slots when the page has `slots` of them.
const fn word_mask(slots: usize, w: usize) -> u64 {
    let rem = slots.saturating_sub(w.saturating_mul(64));
    if rem >= 64 {
        u64::MAX
    } else {
        !(u64::MAX << rem)
    }
}

/// The region offset of slot `w * 64 + bit` of a `bytes`-byte class on page `p`, or `None` if it does not fit a `usize`.
fn slot_offset(p: usize, w: usize, bit: usize, bytes: usize) -> Option<usize> {
    let slot = w.checked_mul(64)?.checked_add(bit)?;
    p.checked_mul(PAGE)?.checked_add(slot.checked_mul(bytes)?)
}

/// A formatted heap, viewed through its metadata bytes. Holds no state of its own, so constructing one per
/// operation (as the kernel does, under its lock) costs a header check.
pub struct KHeap<'m> {
    m: &'m mut [u8],
    pages: usize,
}

/// What `realloc_plan` decided. The heap owns no bytes, so it cannot copy: when `moved`, the CALLER copies
/// `copy_len` bytes from the old offset to `offset` and then calls `free` on the old block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Realloc {
    /// Where the block is now (the old offset when not moved).
    pub offset: usize,
    /// Bytes to carry across: `min(old, new)` when moved, else 0 (nothing moved).
    pub copy_len: usize,
    /// True when `offset` is a NEW block and the old one is still live until the caller frees it.
    pub moved: bool,
}

/// The three exact live counters.
#[derive(Clone, Copy)]
struct Counts {
    allocs: usize,
    bytes: usize,
    requested: usize,
}

/// Where a live allocation sits, as `locate` found it (read-only).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Located {
    Slab { p: usize, class: usize, slot: usize },
    Run { p: usize, pages: usize },
}

fn rd64(m: &[u8], o: usize) -> Option<u64> {
    let b0 = *m.get(o)?;
    let b1 = *m.get(o.checked_add(1)?)?;
    let b2 = *m.get(o.checked_add(2)?)?;
    let b3 = *m.get(o.checked_add(3)?)?;
    let b4 = *m.get(o.checked_add(4)?)?;
    let b5 = *m.get(o.checked_add(5)?)?;
    let b6 = *m.get(o.checked_add(6)?)?;
    let b7 = *m.get(o.checked_add(7)?)?;
    Some(u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]))
}

/// An audit counter sum: an overflow is a finding, never a saturated count.
fn ad(a: usize, b: usize) -> Result<usize, &'static str> {
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err("a counter overflowed"),
    }
}

/// An unreadable-metadata error as the audit's string.
fn ck<T>(r: R<T>) -> Result<T, &'static str> {
    match r {
        Ok(v) => Ok(v),
        Err(_) => Err("metadata unreadable"),
    }
}

impl<'m> KHeap<'m> {
    /// Initialise `meta` for a region of `region_bytes` and return the heap. The first
    /// `ceil(meta_bytes_for(region_bytes) / PAGE)` pages are reserved as metadata and never issued.
    pub fn format(meta: &'m mut [u8], region_bytes: usize) -> R<KHeap<'m>> {
        let pages = region_bytes / PAGE;
        if pages > MAX_PAGES {
            return Err(HeapError::RegionTooLarge { pages });
        }
        let need = meta_bytes_for(region_bytes);
        if meta.len() < need {
            return Err(HeapError::MetadataTooSmall { need, have: meta.len() });
        }
        let meta_pages = need.div_ceil(PAGE);
        if meta_pages >= pages {
            return Err(HeapError::RegionTooSmall { pages });
        }
        let mut k = 0usize;
        while k < need {
            match meta.get_mut(k) {
                Some(b) => *b = 0,
                None => return Err(HeapError::MetadataTooSmall { need, have: meta.len() }),
            }
            k = k.saturating_add(1);
        }
        let mut h = KHeap { m: meta, pages };
        h.w64(H_MAGIC, MAGIC)?;
        h.set(H_PAGES, pages)?;
        h.set(H_META_PAGES, meta_pages)?;
        let mut c = 0usize;
        while c < CLASSES {
            h.w16(partial_at(c), NIL)?;
            c = c.saturating_add(1);
        }
        let Some(data_pages) = pages.checked_sub(meta_pages) else { return Err(HeapError::RegionTooSmall { pages }) };
        h.set(H_FREE_PAGES, data_pages)?;
        h.set(H_HINT, meta_pages)?;
        let mut p = 0usize;
        while p < meta_pages {
            h.w8(at(p, R_KIND), K_META)?;
            p = p.saturating_add(1);
        }
        Ok(h)
    }

    /// View an already formatted heap. Refuses metadata whose magic or geometry does not hold.
    pub fn attach(meta: &'m mut [u8]) -> R<KHeap<'m>> {
        if meta.len() < HEADER {
            return Err(HeapError::NotFormatted);
        }
        if rd64(meta, H_MAGIC) != Some(MAGIC) {
            return Err(HeapError::NotFormatted);
        }
        let Some(raw_pages) = rd64(meta, H_PAGES) else { return Err(HeapError::NotFormatted) };
        let Ok(pages) = usize::try_from(raw_pages) else { return Err(HeapError::NotFormatted) };
        if pages > MAX_PAGES || meta.len() < rec(pages) {
            return Err(HeapError::NotFormatted);
        }
        let h = KHeap { m: meta, pages };
        let (Ok(meta_pages), Ok(free_pages)) = (h.get(H_META_PAGES), h.get(H_FREE_PAGES)) else {
            return Err(HeapError::NotFormatted);
        };
        if meta_pages == 0 || meta_pages >= pages || free_pages > pages {
            return Err(HeapError::NotFormatted);
        }
        Ok(h)
    }

    // ── byte access: every one is a value, never a panic ────────────────────────────────────────────
    fn r8(&self, o: usize) -> R<u8> {
        match self.m.get(o) {
            Some(b) => Ok(*b),
            None => Err(corrupt_at(o)),
        }
    }
    fn w8(&mut self, o: usize, v: u8) -> R<()> {
        match self.m.get_mut(o) {
            Some(b) => {
                *b = v;
                Ok(())
            }
            None => Err(corrupt_at(o)),
        }
    }
    fn r16(&self, o: usize) -> R<u16> {
        let lo = self.r8(o)?;
        let hi = self.r8(o.saturating_add(1))?;
        Ok(u16::from_le_bytes([lo, hi]))
    }
    fn w16(&mut self, o: usize, v: u16) -> R<()> {
        let b = v.to_le_bytes();
        self.w8(o, b[0])?;
        self.w8(o.saturating_add(1), b[1])
    }
    fn r64(&self, o: usize) -> R<u64> {
        match rd64(self.m, o) {
            Some(v) => Ok(v),
            None => Err(corrupt_at(o)),
        }
    }
    fn w64(&mut self, o: usize, v: u64) -> R<()> {
        let b = v.to_le_bytes();
        self.w8(o, b[0])?;
        self.w8(o.saturating_add(1), b[1])?;
        self.w8(o.saturating_add(2), b[2])?;
        self.w8(o.saturating_add(3), b[3])?;
        self.w8(o.saturating_add(4), b[4])?;
        self.w8(o.saturating_add(5), b[5])?;
        self.w8(o.saturating_add(6), b[6])?;
        self.w8(o.saturating_add(7), b[7])
    }
    fn get(&self, field: usize) -> R<usize> {
        match usize::try_from(self.r64(field)?) {
            Ok(v) => Ok(v),
            Err(_) => Err(corrupt_at(field)),
        }
    }
    fn set(&mut self, field: usize, v: usize) -> R<()> {
        self.w64(field, v as u64)
    }
    fn kind(&self, p: usize) -> R<u8> {
        self.r8(at(p, R_KIND))
    }
    fn run_len(&self, p: usize) -> R<usize> {
        let o = at(p, R_RUN);
        let b0 = self.r8(o)?;
        let b1 = self.r8(o.saturating_add(1))?;
        let b2 = self.r8(o.saturating_add(2))?;
        let b3 = self.r8(o.saturating_add(3))?;
        Ok(u32::from_le_bytes([b0, b1, b2, b3]) as usize)
    }
    fn set_run(&mut self, p: usize, v: usize) -> R<()> {
        let o = at(p, R_RUN);
        let Ok(v32) = u32::try_from(v) else { return Err(HeapError::Corrupt { page: p }) };
        let b = v32.to_le_bytes();
        self.w8(o, b[0])?;
        self.w8(o.saturating_add(1), b[1])?;
        self.w8(o.saturating_add(2), b[2])?;
        self.w8(o.saturating_add(3), b[3])
    }
    /// Zero page `p`'s whole record.
    fn zero_rec(&mut self, p: usize) -> R<()> {
        let mut k = 0usize;
        while k < RECORD {
            self.w8(at(p, k), 0)?;
            k = k.saturating_add(1);
        }
        Ok(())
    }
    /// A page index read out of metadata: `Ok(None)` for NIL, `Err` for anything out of range.
    fn link(&self, o: usize, at_page: usize) -> R<Option<usize>> {
        match self.r16(o)? {
            NIL => Ok(None),
            v if (v as usize) < self.pages => Ok(Some(v as usize)),
            _ => Err(HeapError::Corrupt { page: at_page }),
        }
    }
    /// Add `d` to an EXACT counter: an overflow is `Corrupt`, never a saturated (wrong) count.
    fn bump(&mut self, field: usize, d: usize) -> R<()> {
        let Some(v) = self.get(field)?.checked_add(d) else { return Err(corrupt_at(field)) };
        self.set(field, v)
    }
    /// The three live counters, as the header holds them.
    fn counts(&self) -> R<Counts> {
        Ok(Counts { allocs: self.get(H_LIVE_ALLOCS)?, bytes: self.get(H_LIVE_BYTES)?, requested: self.get(H_REQUESTED)? })
    }
    fn store_counts(&mut self, c: Counts) -> R<()> {
        self.set(H_LIVE_ALLOCS, c.allocs)?;
        self.set(H_LIVE_BYTES, c.bytes)?;
        self.set(H_REQUESTED, c.requested)
    }
    /// What the counters read after one more allocation of `size` (consuming `consumed`), or `Corrupt` if that overflows.
    /// Computed BEFORE anything is written, so a refusal changes nothing.
    fn counts_after_alloc(&self, size: usize, consumed: usize) -> R<Counts> {
        let c = self.counts()?;
        match (c.allocs.checked_add(1), c.bytes.checked_add(consumed), c.requested.checked_add(size)) {
            (Some(allocs), Some(bytes), Some(requested)) => Ok(Counts { allocs, bytes, requested }),
            _ => Err(corrupt_at(H_LIVE_ALLOCS)),
        }
    }
    /// What the counters read after freeing a block of `size` (consuming `consumed`), or `Corrupt` if a counter is smaller than
    /// the block it is supposed to include -- the counters then disagree with the records, and a free that "succeeded" by clamping
    /// would hide it. Computed before anything is written.
    fn counts_after_free(&self, size: usize, consumed: usize) -> R<Counts> {
        let c = self.counts()?;
        match (c.allocs.checked_sub(1), c.bytes.checked_sub(consumed), c.requested.checked_sub(size)) {
            (Some(allocs), Some(bytes), Some(requested)) => Ok(Counts { allocs, bytes, requested }),
            _ => Err(corrupt_at(H_LIVE_ALLOCS)),
        }
    }
    /// Could `n` pages go back to the pool without the free count passing the page count? Checked before a free writes anything.
    fn can_give(&self, n: usize) -> R<()> {
        match self.get(H_FREE_PAGES)?.checked_add(n) {
            Some(v) if v <= self.pages => Ok(()),
            _ => Err(corrupt_at(H_FREE_PAGES)),
        }
    }
    /// A STATISTIC: counts events, wraps at 2^64 (never reached; the value decides nothing).
    fn tick(&mut self, field: usize) -> R<()> {
        let v = self.r64(field)?.wrapping_add(1);
        self.w64(field, v)
    }

    /// The counters. Header bytes cannot be out of range after `format` / `attach`; a read that somehow is reports 0.
    pub fn stats(&self) -> Stats {
        Stats {
            pages: self.pages,
            meta_pages: self.get(H_META_PAGES).unwrap_or(0),
            free_pages: self.get(H_FREE_PAGES).unwrap_or(0),
            live_allocs: self.get(H_LIVE_ALLOCS).unwrap_or(0),
            live_bytes: self.get(H_LIVE_BYTES).unwrap_or(0),
            requested_live_bytes: self.get(H_REQUESTED).unwrap_or(0),
            high_water_bytes: self.get(H_HIGH_WATER).unwrap_or(0),
            total_allocs: self.r64(H_TOTAL_ALLOCS).unwrap_or(0),
            total_frees: self.r64(H_TOTAL_FREES).unwrap_or(0),
            failed_allocs: self.r64(H_FAILED).unwrap_or(0),
            refused_frees: self.r64(H_REFUSED).unwrap_or(0),
        }
    }

    /// The longest run of free pages, in pages. O(pages); for diagnostics.
    pub fn largest_free_run(&self) -> usize {
        let (mut best, mut cur) = (0usize, 0usize);
        let mut p = 0usize;
        while p < self.pages {
            if self.kind(p) == Ok(K_FREE) {
                cur = cur.saturating_add(1);
                best = best.max(cur);
            } else {
                cur = 0;
            }
            p = p.saturating_add(1);
        }
        best
    }

    /// Allocate `size` bytes at a multiple of `align`. Returns the OFFSET into the region.
    pub fn alloc(&mut self, size: usize, align: usize) -> R<usize> {
        match self.alloc_exact(size, align) {
            Ok(off) => Ok(off),
            Err(e) => {
                let _ = self.tick(H_FAILED); // a statistic
                Err(e)
            }
        }
    }

    fn alloc_exact(&mut self, size: usize, align: usize) -> R<usize> {
        let s = shape(size, align)?;
        let consumed = s.consumed();
        // A request bigger than the whole region can never be served: that is exhaustion (a property of the request), not corruption.
        let Some(region) = self.pages.checked_mul(PAGE) else { return Err(corrupt_at(H_PAGES)) };
        if consumed > region {
            return Err(HeapError::Exhausted { size, align, need: consumed });
        }
        // The exact counters first: if they cannot take one more block, nothing is written and the caller is told why.
        let next = self.counts_after_alloc(size, consumed)?;
        let off = match s {
            Shape::Slab { class, bytes } => self.slab_alloc(class, bytes),
            Shape::Run { pages, stride, .. } => self.run_alloc(pages, stride),
        };
        let off = match off {
            Ok(o) => o,
            Err(HeapError::Exhausted { .. }) => return Err(HeapError::Exhausted { size, align, need: consumed }),
            Err(e) => return Err(e),
        };
        self.store_counts(next)?;
        self.tick(H_TOTAL_ALLOCS)?;
        if next.bytes > self.get(H_HIGH_WATER)? {
            self.set(H_HIGH_WATER, next.bytes)?;
        }
        Ok(off)
    }

    /// Free the allocation at `offset` that was made with `size` and `align`. Validated in full first: a
    /// refusal changes nothing but the refused-free counter.
    pub fn free(&mut self, offset: usize, size: usize, align: usize) -> R<()> {
        match self.free_exact(offset, size, align) {
            Ok(()) => Ok(()),
            Err(e) => {
                let _ = self.tick(H_REFUSED); // a statistic
                Err(e)
            }
        }
    }

    fn free_exact(&mut self, offset: usize, size: usize, align: usize) -> R<()> {
        let loc = self.locate(offset, size, align)?;
        // Every exact precondition BEFORE the first write: the block's byte count, the counters that must include it, and room in the
        // free-page count for the pages it gives back. A heap whose counters disagree with its records refuses here, and stays as it was.
        let (consumed, give) = match loc {
            Located::Slab { class, .. } => match class_bytes(class) {
                Some(b) => (b, 1usize),
                None => return Err(corrupt_at(offset)),
            },
            Located::Run { pages, .. } => match pages.checked_mul(PAGE) {
                Some(b) => (b, pages),
                None => return Err(corrupt_at(offset)),
            },
        };
        let next = self.counts_after_free(size, consumed)?;
        self.can_give(give)?;
        let freed = match loc {
            Located::Slab { p, class, slot } => self.slab_free(p, class, slot, offset)?,
            Located::Run { p, pages } => self.run_free(p, pages)?,
        };
        if freed != consumed {
            return Err(corrupt_at(offset));
        }
        self.store_counts(next)?;
        self.tick(H_TOTAL_FREES)
    }

    /// **REALLOC, as a decision** (HEAP-1). `offset` must be a live allocation made with (`old_size`, `align`) --
    /// otherwise the same named refusal `free` gives, and NOTHING is changed (the old block is checked before a new one
    /// is taken). If the new size has the same shape (same size class, or the same page count) the block stays where it
    /// is. Otherwise a new block is allocated and the caller copies `copy_len = min(old, new)` bytes and frees the old
    /// one; when the new block cannot be had, the old one is untouched and still live (`Exhausted`).
    pub fn realloc_plan(&mut self, offset: usize, old_size: usize, align: usize, new_size: usize) -> R<Realloc> {
        let old_shape = shape(old_size, align)?;
        let new_shape = shape(new_size, align)?;
        self.locate(offset, old_size, align)?;
        if old_shape == new_shape {
            // Same block, new size: the requested-bytes counter moves by exactly (new - old); a counter that cannot is Corrupt.
            let c = self.counts()?;
            let Some(rest) = c.requested.checked_sub(old_size) else { return Err(corrupt_at(H_REQUESTED)) };
            let Some(requested) = rest.checked_add(new_size) else { return Err(corrupt_at(H_REQUESTED)) };
            self.set(H_REQUESTED, requested)?;
            return Ok(Realloc { offset, copy_len: 0, moved: false });
        }
        let new_off = self.alloc(new_size, align)?;
        Ok(Realloc { offset: new_off, copy_len: old_size.min(new_size), moved: true })
    }

    /// READ-ONLY: is `offset` the start of a live allocation of exactly this layout, and where. Every refusal `free` can
    /// give is given here, before anything is written.
    fn locate(&self, offset: usize, size: usize, align: usize) -> R<Located> {
        let s = shape(size, align)?;
        let Some(limit) = self.pages.checked_mul(PAGE) else { return Err(corrupt_at(H_PAGES)) };
        if offset >= limit {
            return Err(HeapError::FreeOutsideRegion { offset });
        }
        let p = offset / PAGE;
        let in_page = offset % PAGE;
        match self.kind(p)? {
            K_SLAB => {
                let class = self.r8(at(p, R_CLASS))? as usize;
                let Some(held) = class_bytes(class) else { return Err(HeapError::Corrupt { page: p }) };
                if !in_page.is_multiple_of(held) {
                    return Err(HeapError::FreeMisaligned { offset });
                }
                match s {
                    Shape::Slab { bytes, .. } if bytes == held => {
                        let Some(slot) = in_page.checked_div(held) else { return Err(HeapError::Corrupt { page: p }) };
                        Ok(Located::Slab { p, class, slot })
                    }
                    _ => Err(HeapError::LayoutMismatch { offset, size, align, held }),
                }
            }
            K_HEAD => {
                if in_page != 0 {
                    return Err(HeapError::FreeMisaligned { offset });
                }
                let held_pages = self.run_len(p)?;
                match s {
                    Shape::Run { pages, stride, .. } if pages == held_pages && p.is_multiple_of(stride) => Ok(Located::Run { p, pages }),
                    _ => Err(HeapError::LayoutMismatch { offset, size, align, held: held_pages.saturating_mul(PAGE) /* an error REPORT, not a decision */ }),
                }
            }
            K_TAIL => Err(HeapError::FreeMisaligned { offset }),
            K_FREE => Err(HeapError::DoubleFree { offset }),
            K_META => Err(HeapError::FreeOfMetadata { offset }),
            _ => Err(HeapError::Corrupt { page: p }),
        }
    }

    // ── size-class pages ─────────────────────────────────────────────────────────────────────────────
    fn slab_alloc(&mut self, class: usize, bytes: usize) -> R<usize> {
        let Some(slots) = PAGE.checked_div(bytes) else { return Err(HeapError::Corrupt { page: 0 }) };
        let head = self.link(partial_at(class), 0)?;
        let p = match head {
            Some(p) => p,
            None => {
                let Some(p) = self.find_run(1, 1)? else {
                    return Err(HeapError::Exhausted { size: bytes, align: bytes, need: bytes });
                };
                self.take_pages(p, 1)?;
                self.zero_rec(p)?;
                self.w8(at(p, R_KIND), K_SLAB)?;
                self.w8(at(p, R_CLASS), class as u8)?;
                self.w16(at(p, R_NEXT), NIL)?;
                self.w16(at(p, R_PREV), NIL)?;
                self.push_partial(class, p)?;
                p
            }
        };
        let used = self.r16(at(p, R_USED))? as usize;
        if self.r8(at(p, R_KIND))? != K_SLAB || self.r8(at(p, R_CLASS))? as usize != class || used >= slots {
            return Err(HeapError::Corrupt { page: p });
        }
        let Some(new_used) = used.checked_add(1) else { return Err(HeapError::Corrupt { page: p }) };
        let mut slot = None;
        let mut w = 0usize;
        while w < 4 {
            let free = !self.r64(bits_at(p, w))? & word_mask(slots, w);
            if free != 0 {
                slot = Some((w, free.trailing_zeros() as usize));
                break;
            }
            w = w.saturating_add(1);
        }
        let Some((w, bit)) = slot else {
            return Err(HeapError::Corrupt { page: p });
        };
        let Some(off) = slot_offset(p, w, bit, bytes) else { return Err(HeapError::Corrupt { page: p }) };
        if new_used == slots {
            self.remove_partial(class, p)?;
        }
        let o = bits_at(p, w);
        let word = self.r64(o)? | (1u64 << (bit & 63));
        self.w64(o, word)?;
        self.w16(at(p, R_USED), new_used as u16)?;
        Ok(off)
    }

    fn slab_free(&mut self, p: usize, class: usize, slot: usize, offset: usize) -> R<usize> {
        let Some(bytes) = class_bytes(class) else { return Err(HeapError::Corrupt { page: p }) };
        let Some(slots) = PAGE.checked_div(bytes) else { return Err(HeapError::Corrupt { page: p }) };
        let used = self.r16(at(p, R_USED))? as usize;
        if used == 0 || used > slots {
            return Err(HeapError::Corrupt { page: p });
        }
        let Some(new_used) = used.checked_sub(1) else { return Err(HeapError::Corrupt { page: p }) };
        let o = bits_at(p, slot / 64);
        let bit = 1u64 << (slot % 64);
        let word = self.r64(o)?;
        if word & bit == 0 {
            return Err(HeapError::DoubleFree { offset });
        }
        // List surgery FIRST: it validates links and may refuse; nothing below can.
        if used == 1 {
            self.remove_partial(class, p)?;
        } else if used == slots {
            self.push_partial(class, p)?;
        }
        self.w64(o, word & !bit)?;
        if used == 1 {
            self.zero_rec(p)?;
            self.give_pages(p, 1)?;
        } else {
            self.w16(at(p, R_USED), new_used as u16)?;
        }
        Ok(bytes)
    }

    fn push_partial(&mut self, class: usize, p: usize) -> R<()> {
        let head = self.link(partial_at(class), p)?;
        if let Some(h) = head {
            if h == p || self.kind(h)? != K_SLAB {
                return Err(HeapError::Corrupt { page: h });
            }
            self.w16(at(h, R_PREV), p as u16)?;
        }
        let next_v = match head {
            Some(h) => h as u16,
            None => NIL,
        };
        self.w16(at(p, R_NEXT), next_v)?;
        self.w16(at(p, R_PREV), NIL)?;
        self.w16(partial_at(class), p as u16)
    }

    fn remove_partial(&mut self, class: usize, p: usize) -> R<()> {
        let prev = self.link(at(p, R_PREV), p)?;
        let next = self.link(at(p, R_NEXT), p)?;
        match prev {
            None => {
                if self.link(partial_at(class), p)? != Some(p) {
                    return Err(HeapError::Corrupt { page: p });
                }
            }
            Some(q) => {
                if self.link(at(q, R_NEXT), q)? != Some(p) {
                    return Err(HeapError::Corrupt { page: q });
                }
            }
        }
        if let Some(n) = next {
            if self.link(at(n, R_PREV), n)? != Some(p) {
                return Err(HeapError::Corrupt { page: n });
            }
        }
        let next_v = match next {
            Some(n) => n as u16,
            None => NIL,
        };
        let prev_v = match prev {
            Some(q) => q as u16,
            None => NIL,
        };
        match prev {
            None => self.w16(partial_at(class), next_v)?,
            Some(q) => self.w16(at(q, R_NEXT), next_v)?,
        }
        if let Some(n) = next {
            self.w16(at(n, R_PREV), prev_v)?;
        }
        self.w16(at(p, R_NEXT), NIL)?;
        self.w16(at(p, R_PREV), NIL)
    }

    // ── page runs ────────────────────────────────────────────────────────────────────────────────────
    /// First fit: the lowest page index `i`, a multiple of `stride`, with `[i, i + n)` all free. `Ok(None)` = none.
    fn find_run(&self, n: usize, stride: usize) -> R<Option<usize>> {
        if n == 0 {
            return Ok(None);
        }
        let floor = self.get(H_HINT)?.max(self.get(H_META_PAGES)?);
        let Some(mut i) = round_up(floor, stride) else { return Ok(None) };
        loop {
            let end = match i.checked_add(n) {
                Some(e) if e <= self.pages => e,
                _ => return Ok(None),
            };
            let mut j = i;
            let mut blocked = None;
            while j < end {
                let k = self.kind(j)?;
                if k == K_FREE {
                    j = j.saturating_add(1);
                } else {
                    let skip = if k == K_HEAD { self.run_len(j)?.max(1) } else { 1 };
                    let Some(nj) = j.checked_add(skip) else { return Err(HeapError::Corrupt { page: j }) };
                    blocked = Some(nj);
                    break;
                }
            }
            match blocked {
                None => return Ok(Some(i)),
                Some(next) => match round_up(next, stride) {
                    Some(v) => i = v,
                    None => return Ok(None),
                },
            }
        }
    }

    fn run_alloc(&mut self, n: usize, stride: usize) -> R<usize> {
        let none = HeapError::Exhausted { size: 0, align: 0, need: 0 };
        if n == 0 || n > self.pages || stride > self.pages {
            return Err(none);
        }
        let Some(p) = self.find_run(n, stride)? else { return Err(none) };
        let Some(end) = p.checked_add(n) else { return Err(HeapError::Corrupt { page: p }) };
        let Some(off) = p.checked_mul(PAGE) else { return Err(HeapError::Corrupt { page: p }) };
        self.take_pages(p, n)?;
        let mut q = p;
        while q < end {
            self.zero_rec(q)?;
            if q == p {
                self.w8(at(q, R_KIND), K_HEAD)?;
                self.set_run(q, n)?;
            } else {
                self.w8(at(q, R_KIND), K_TAIL)?;
                self.set_run(q, p)?;
            }
            q = q.saturating_add(1);
        }
        Ok(off)
    }

    fn run_free(&mut self, p: usize, n: usize) -> R<usize> {
        let end = match p.checked_add(n) {
            Some(e) if n != 0 && e <= self.pages => e,
            _ => return Err(HeapError::Corrupt { page: p }),
        };
        let Some(bytes) = n.checked_mul(PAGE) else { return Err(HeapError::Corrupt { page: p }) };
        let mut q = p.saturating_add(1);
        while q < end {
            if self.kind(q)? != K_TAIL || self.run_len(q)? != p {
                return Err(HeapError::Corrupt { page: q });
            }
            q = q.saturating_add(1);
        }
        let mut q = p;
        while q < end {
            self.zero_rec(q)?;
            q = q.saturating_add(1);
        }
        self.give_pages(p, n)?;
        Ok(bytes)
    }

    fn take_pages(&mut self, p: usize, n: usize) -> R<()> {
        // both exact values are computed before either is written
        let Some(free) = self.get(H_FREE_PAGES)?.checked_sub(n) else { return Err(corrupt_at(H_FREE_PAGES)) };
        let hint = self.get(H_HINT)?;
        let new_hint = if p == hint {
            let Some(h) = p.checked_add(n) else { return Err(HeapError::Corrupt { page: p }) };
            h
        } else {
            hint
        };
        self.set(H_FREE_PAGES, free)?;
        self.set(H_HINT, new_hint)
    }

    fn give_pages(&mut self, p: usize, n: usize) -> R<()> {
        self.bump(H_FREE_PAGES, n)?;
        if p < self.get(H_HINT)? {
            self.set(H_HINT, p)?;
        }
        Ok(())
    }

    /// **The full audit**, for tests: every invariant the operations above rely on, recomputed from the
    /// records. O(pages). Not called by the kernel. Panic-free like the rest: a metadata read that fails is a named refusal.
    pub fn check(&self) -> Result<(), &'static str> {
        const BAD: &str = "metadata unreadable";
        const OVF: &str = "a counter overflowed";
        let meta_pages = ck(self.get(H_META_PAGES))?;
        let hint = ck(self.get(H_HINT))?;
        let (mut free, mut live_bytes, mut live_allocs) = (0usize, 0usize, 0usize);
        let mut listed = [0usize; CLASSES];
        let mut p = 0usize;
        while p < self.pages {
            match ck(self.kind(p))? {
                K_META if p < meta_pages => p = p.saturating_add(1),
                K_FREE if p >= meta_pages => {
                    free = ad(free, 1)?;
                    if p < hint {
                        return Err("a free page lies below the hint");
                    }
                    p = p.saturating_add(1);
                }
                K_HEAD => {
                    let n = ck(self.run_len(p))?;
                    let end = match p.checked_add(n) {
                        Some(e) if n != 0 && e <= self.pages => e,
                        _ => return Err("run length out of range"),
                    };
                    let mut q = p.saturating_add(1);
                    while q < end {
                        if ck(self.kind(q))? != K_TAIL || ck(self.run_len(q))? != p {
                            return Err("run tail does not name its head");
                        }
                        q = q.saturating_add(1);
                    }
                    let Some(b) = n.checked_mul(PAGE) else { return Err(OVF) };
                    let Some(lb) = live_bytes.checked_add(b) else { return Err(OVF) };
                    live_bytes = lb;
                    live_allocs = ad(live_allocs, 1)?;
                    p = end;
                }
                K_SLAB => {
                    let class = ck(self.r8(at(p, R_CLASS)))? as usize;
                    let Some(bytes) = class_bytes(class) else { return Err("slab class out of range") };
                    let Some(slots) = PAGE.checked_div(bytes) else { return Err(BAD) };
                    let mut pop = 0usize;
                    let mut w = 0usize;
                    while w < 4 {
                        let word = ck(self.r64(bits_at(p, w)))?;
                        if word & !word_mask(slots, w) != 0 {
                            return Err("bitmap bit set beyond the page's slots");
                        }
                        pop = ad(pop, word.count_ones() as usize)?;
                        w = w.saturating_add(1);
                    }
                    let used = ck(self.r16(at(p, R_USED)))? as usize;
                    if pop != used || used == 0 {
                        return Err("slab used count disagrees with its bitmap, or an empty slab page was kept");
                    }
                    if used < slots {
                        if let Some(slot) = listed.get_mut(class) {
                            *slot = ad(*slot, 1)?;
                        }
                    }
                    let Some(b) = used.checked_mul(bytes) else { return Err(OVF) };
                    let Some(lb) = live_bytes.checked_add(b) else { return Err(OVF) };
                    live_bytes = lb;
                    live_allocs = ad(live_allocs, used)?;
                    p = p.saturating_add(1);
                }
                _ => return Err("page kind invalid for its position"),
            }
        }
        if free != ck(self.get(H_FREE_PAGES))? {
            return Err("free page count disagrees with the header");
        }
        if live_bytes != ck(self.get(H_LIVE_BYTES))? || live_allocs != ck(self.get(H_LIVE_ALLOCS))? {
            return Err("live counters disagree with the records");
        }
        let mut class = 0usize;
        while class < CLASSES {
            let want = listed.get(class).copied().unwrap_or(0);
            let Some(cb) = class_bytes(class) else { return Err(BAD) };
            let Some(slots) = PAGE.checked_div(cb) else { return Err(BAD) };
            let mut n = 0usize;
            let mut prev: Option<usize> = None;
            let mut cur = match self.link(partial_at(class), 0) {
                Ok(v) => v,
                Err(_) => return Err("partial head out of range"),
            };
            while let Some(q) = cur {
                n = n.saturating_add(1);
                if n > self.pages {
                    return Err("partial list cycles");
                }
                if ck(self.kind(q))? != K_SLAB || ck(self.r8(at(q, R_CLASS)))? as usize != class {
                    return Err("partial list holds a page of another kind or class");
                }
                let used = ck(self.r16(at(q, R_USED)))? as usize;
                if used == 0 || used >= slots {
                    return Err("partial list holds a full or empty page");
                }
                match self.link(at(q, R_PREV), q) {
                    Ok(v) if v == prev => {}
                    Ok(_) => return Err("partial list prev link is wrong"),
                    Err(_) => return Err("prev link out of range"),
                }
                prev = Some(q);
                cur = match self.link(at(q, R_NEXT), q) {
                    Ok(v) => v,
                    Err(_) => return Err("next link out of range"),
                };
            }
            if n != want {
                return Err("partial list misses a page with a free slot");
            }
            class = class.saturating_add(1);
        }
        if ck(self.get(H_HIGH_WATER))? < live_bytes {
            return Err("high-water mark below live bytes");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shapes_are_the_documented_ones() {
        assert_eq!(shape(1, 1), Ok(Shape::Slab { class: 0, bytes: 16 }));
        assert_eq!(shape(17, 1), Ok(Shape::Slab { class: 1, bytes: 32 }));
        assert_eq!(shape(8, 64), Ok(Shape::Slab { class: 2, bytes: 64 }));
        assert_eq!(shape(2048, 1), Ok(Shape::Slab { class: 7, bytes: 2048 }));
        assert_eq!(shape(2049, 1), Ok(Shape::Run { pages: 1, bytes: 4096, stride: 1 }));
        assert_eq!(shape(10, 4096), Ok(Shape::Run { pages: 1, bytes: 4096, stride: 1 }));
        assert_eq!(shape(4097, 8192), Ok(Shape::Run { pages: 2, bytes: 8192, stride: 2 }));
        // a request too big to count in bytes is refused, never saturated into a smaller one
        assert!(matches!(shape(usize::MAX, 1), Err(HeapError::Exhausted { .. })));
        assert_eq!(shape(0, 1), Err(HeapError::BadLayout { size: 0, align: 1 }));
        assert_eq!(shape(1, 3), Err(HeapError::BadLayout { size: 1, align: 3 }));
    }
}
