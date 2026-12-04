// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The firmware exit and the memory map it leaves behind (`exit_uefi`, `record_usable_ram_ranges`, the conventional / loader range tables).
//!
//! Moved WHOLE out of `main.rs` (release_lean, 2026-10-31) so the lean release loader (`lean.rs`, feature `release_lean`) and the full loader
//! (`main.rs`) share ONE copy of the one firmware transition (KERNEL-FIRST-2: no duplicate). Nothing in it changed.

/// Leave UEFI boot services so SYNTHYRION owns the machine outright (no firmware beneath). Reads the BootServices
/// table out of the EFI System Table by ABI offset, gets the current memory map (its key), and calls
/// ExitBootServices with that key — retrying if the map shifts underneath us. After this returns true, no UEFI
/// service exists; we keep only what we own directly (the 16550 serial port, our GDT/IDT/paging). Offsets are
/// fixed by the UEFI spec: SystemTable.BootServices @96; BootServices.GetMemoryMap @56, ExitBootServices @232.
///
/// # Safety
/// THE OBLIGATION EVERY FIRMWARE PRIMITIVE IN THIS FILE SHARES, stated once here and referred to by
/// the rest: `systab` must be the live `EFI_SYSTEM_TABLE` this image was entered with, and boot
/// services must not yet have been exited. It is the caller's because neither fact is visible from
/// inside — a system table is a bare `*mut c_void` with no tag, and "boot services still exist" is a
/// property of *when* this runs, not of any value in scope. What it buys is the `+96` dereference
/// and, past that, `transmute` of the words at `+56` and `+232` into `efiapi` fn pointers **and
/// calls through both**. That is the sharp end everywhere in this family: a stale table does not
/// produce a wrong answer, it produces a jump to whatever integer sat at the offset.
///
/// `image` must be this image's own handle, as passed to `efi_main` — `ExitBootServices` takes it as
/// the caller's identity and firmware rejects a handle that is not the running image's.
///
/// What the caller does NOT owe: `bs` is null-checked, `GetMemoryMap` failure returns `false` rather
/// than proceeding, and the map buffer is a fixed 32 KiB `static mut` whose size is passed to
/// firmware by pointer — a map too large returns an error and is refused, never truncated.
///
/// Guarantor: the caller. In this tree that is `efi_main` exclusively, which holds both values as
/// the arguments of its own `efiapi` entry point.
#[allow(unsafe_code)] // the boot transition off firmware — raw ABI table walk + two firmware calls, nothing else
pub(crate) unsafe fn exit_uefi(image: *mut core::ffi::c_void, systab: *mut core::ffi::c_void) -> Result<u32, (u32, usize)> {
    type GetMemoryMap = extern "efiapi" fn(*mut usize, *mut u8, *mut usize, *mut usize, *mut u32) -> usize;
    type ExitBootServices = extern "efiapi" fn(*mut core::ffi::c_void, usize) -> usize;

    let bs = *((systab as *const u8).add(96) as *const *const u8); // EFI_SYSTEM_TABLE.BootServices
    if bs.is_null() {
        return Err((0, 0));
    }
    let get_mmap: GetMemoryMap = core::mem::transmute(*(bs.add(56) as *const usize));
    let exit_bs: ExitBootServices = core::mem::transmute(*(bs.add(232) as *const usize));

    let buf = core::ptr::addr_of_mut!(EXIT_MMAP) as *mut u8;
    // RETURNS WHICH ATTEMPT SUCCEEDED, or how many were made and the last status (lane KERN11): a
    // `bool` could not say whether the test server left firmware on the first try, the eighth, or never.
    let mut last = 0usize;
    for attempt in 1..=8u32 {
        let mut size: usize = 32768;
        let (mut key, mut dsize, mut dver): (usize, usize, u32) = (0, 0, 0);
        let st = get_mmap(&mut size, buf, &mut key, &mut dsize, &mut dver);
        if st != 0 {
            return Err((attempt, st)); // map didn't fit / error — stay on firmware
        }
        last = exit_bs(image, key);
        if last == 0 {
            // KERN14 2026-09-25 (K1-e): the descriptors GetMemoryMap just filled ARE the map
            // ExitBootServices just accepted — this is the only correct copy to hand to
            // `record_usable_ram_ranges` below (a map fetched again after this point would need a
            // firmware service that no longer exists). Stashed in module statics because this
            // function's own local `size`/`dsize`/`dver` do not survive its return, and the call site
            // needs them exactly once, right after `Ok`.
            EXIT_MMAP_LEN = size;
            EXIT_MMAP_DSIZE = dsize;
            return Ok(attempt); // firmware boot services are gone; the machine is ours
        }
        // EFI_INVALID_PARAMETER: the map changed since GetMemoryMap — fetch a fresh key and retry
    }
    Err((8, last))
}

/// The `GetMemoryMap` descriptor buffer `exit_uefi` fills on its winning attempt, and how much of it
/// firmware actually used — read by [`record_usable_ram_ranges`] exactly once, right after `exit_uefi`
/// returns `Ok`. Module-level (not a local inside `exit_uefi`) because the caller needs it after that
/// function has already returned; `EXIT_MMAP_LEN`/`EXIT_MMAP_DSIZE` are `0` until a successful exit
/// sets them, which is also how [`record_usable_ram_ranges`] tells "never ran" from "an empty map".
static mut EXIT_MMAP: [u8; 32768] = [0; 32768];
static mut EXIT_MMAP_LEN: usize = 0;
static mut EXIT_MMAP_DSIZE: usize = 0;

/// Highest physical address any RAM-like range of this boot's memory map reaches (conventional, loader, boot/runtime
/// services, ACPI): what the K23 identity IOMMU domain must cover so ring-0 DMA keeps working with translation on.
pub(crate) static RAM_TOP: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Parse `exit_uefi`'s own captured `GetMemoryMap` descriptors into `(base, end_exclusive, type)`
/// ranges and hand them to [`synthyrion_hal::set_memory_ranges`] — the wiring the K1-d fix's own doc
/// comments (`synthyrion_hal::host_paging_frames`, `synthyrion_hal::frame_is_usable_ram`) already described as
/// existing. KERN14 2026-09-25 (K1-e): **it did not exist.** `set_memory_ranges` was never called
/// anywhere in this crate — confirmed by `grep -rn set_memory_ranges boot_uefi/src` returning nothing
/// before this commit — so every K1-d/KR3e run's "usable RAM" check ran PERMISSIVE the entire time
/// (`frame_is_usable_ram`'s own documented fallback for "no map recorded yet"), identical to the
/// pre-fix behaviour it was meant to replace. This is the missing half of the fix, not a second one.
///
/// # Safety
/// Must be called at most once, after `exit_uefi` returned `Ok` and before anything dereferences a
/// page-table frame (stage 2 onward) — the same obligation the module doc above `host_paging_frames`
/// already names. Reads only `EXIT_MMAP[..EXIT_MMAP_LEN]`, in `EXIT_MMAP_DSIZE`-sized strides, both of
/// which `exit_uefi` set from firmware's own `GetMemoryMap` output (bounded, never assumed).
/// EFI_MEMORY_DESCRIPTOR field offsets (Type @0 as u32, PhysicalStart @8, NumberOfPages @24) are fixed
/// by the UEFI spec regardless of `desc_size`, which only sets the STRIDE between entries (firmware
/// may report a larger one for forward compatibility; this walk respects that and reads nothing past
/// each descriptor's own fixed fields).
#[allow(unsafe_code)] // firmware ABI walk class, same as `exit_uefi`/`probe_dmar` above
pub(crate) unsafe fn record_usable_ram_ranges() -> usize {
    let dsize = EXIT_MMAP_DSIZE;
    let len = EXIT_MMAP_LEN;
    const EXIT_MMAP_CAP: usize = 32768; // must match `EXIT_MMAP`'s own declared size above
    if dsize < 24 + 8 || len == 0 || len > EXIT_MMAP_CAP {
        return 0; // never ran, or a descriptor too small to hold NumberOfPages — nothing to record
    }
    let buf = core::ptr::addr_of!(EXIT_MMAP) as *const u8;
    let n = len / dsize;
    let mut ranges: alloc::vec::Vec<(u64, u64, u32)> = alloc::vec::Vec::with_capacity(n);
    for i in 0..n {
        let d = buf.add(i * dsize);
        let ty = core::ptr::read_unaligned(d as *const u32);
        let base = core::ptr::read_unaligned(d.add(8) as *const u64);
        let pages = core::ptr::read_unaligned(d.add(24) as *const u64);
        let Some(span) = pages.checked_mul(4096) else { continue }; // a page count that cannot be a
        // byte span is not a range firmware could have meant; skip rather than wrap into a false one
        let Some(end) = base.checked_add(span) else { continue };
        ranges.push((base, end, ty));
        if matches!(ty, 1..=7 | 9 | 10 | 14) && end > RAM_TOP.load(core::sync::atomic::Ordering::Relaxed) {
            RAM_TOP.store(end, core::sync::atomic::Ordering::Relaxed);
        }
    }
    store_mem_ranges(&ranges);
    synthyrion_hal::set_memory_ranges(&ranges)
}

// F24 part 2: the conventional-memory (type 7) and loader (types 1 = LoaderCode, 2 = LoaderData: THIS IMAGE and the loader) descriptors of the map `exit_uefi` captured, kept in plain
// atomics so reading them needs no `unsafe`. Up to `MEM_SLOTS` of each; a map with more is truncated and the truncation is visible in `MEM_*_COUNT` (never silent: the count is the number stored).
const MEM_SLOTS: usize = 32;
#[allow(clippy::declare_interior_mutable_const)] // a const initialiser for the array repeat expressions below: each element is its own fresh atomic, never a shared one
const Z: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
static MEM_CONV: [(core::sync::atomic::AtomicU64, core::sync::atomic::AtomicU64); MEM_SLOTS] = [const { (Z, Z) }; MEM_SLOTS];
static MEM_LOADER: [(core::sync::atomic::AtomicU64, core::sync::atomic::AtomicU64); MEM_SLOTS] = [const { (Z, Z) }; MEM_SLOTS];
static MEM_CONV_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
static MEM_LOADER_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

fn store_mem_ranges(ranges: &[(u64, u64, u32)]) {
    use core::sync::atomic::Ordering::SeqCst;
    let (mut nc, mut nl) = (0usize, 0usize);
    for &(base, end, ty) in ranges {
        if ty == 7 && nc < MEM_SLOTS {
            MEM_CONV[nc].0.store(base, SeqCst);
            MEM_CONV[nc].1.store(end, SeqCst);
            nc += 1;
        } else if matches!(ty, 1 | 2) && nl < MEM_SLOTS {
            MEM_LOADER[nl].0.store(base, SeqCst);
            MEM_LOADER[nl].1.store(end, SeqCst);
            nl += 1;
        }
    }
    MEM_CONV_COUNT.store(nc, SeqCst);
    MEM_LOADER_COUNT.store(nl, SeqCst);
}

fn mem_ranges(table: &[(core::sync::atomic::AtomicU64, core::sync::atomic::AtomicU64); MEM_SLOTS], count: &core::sync::atomic::AtomicUsize) -> alloc::vec::Vec<(u64, u64)> {
    use core::sync::atomic::Ordering::SeqCst;
    (0..count.load(SeqCst).min(MEM_SLOTS)).map(|i| (table[i].0.load(SeqCst), table[i].1.load(SeqCst))).collect()
}

/// The firmware map's conventional-memory ranges `(start, end)`.
#[allow(dead_code)] // the lean release loader (`lean.rs`) shares this file and does not read the map back
pub(crate) fn mem_conventional() -> alloc::vec::Vec<(u64, u64)> {
    mem_ranges(&MEM_CONV, &MEM_CONV_COUNT)
}

/// The loader's ranges `(start, end)`: where this image and the loader live.
#[allow(dead_code)]
pub(crate) fn mem_loader() -> alloc::vec::Vec<(u64, u64)> {
    mem_ranges(&MEM_LOADER, &MEM_LOADER_COUNT)
}
