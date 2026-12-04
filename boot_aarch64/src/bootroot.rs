// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F24 (d): the AArch64 image boots a ROOT TASK through `Kernel::boot_root_task`, over REAL memory from the device tree (B17 left this image on the model arena; the x86 UEFI image has done
//! this since 2026-10-21). The memory the kernel treats as its own is the device tree's RAM, minus everything this image occupies (the low part of RAM up to the end of the heap, which holds
//! the kernel, its stack and the device-tree blob when the loader put it there) and minus the blob itself; the kernel is told that minus as RESERVED, so a region that overlapped it would be
//! refused. The boot then admits exactly ONE task, which holds every capability the boot information declares; the second task is made by the root's own authority (retyped out of its first
//! untyped, admitted with the spawn authority) and object creation is sealed.
//!
//! Read back, not assumed: every verdict below is read from the kernel after the boot. What this is NOT (said at the granularity of the mechanism): the untyped frames are not BACKED by mappings
//! (the kernel keeps their contents in its model), so this says which memory the kernel treats as its own, not that an EL0 task can touch it; and the root task does not yet RECEIVE the encoded
//! boot information in its own address space (that needs the kernel-gate wiring, F24 b). QEMU virt only; no ARM silicon.
use synthyrion_caps::Rights;
use core::sync::atomic::{AtomicU64, Ordering::SeqCst};
use microkernel::{BootDevice, Kernel, PhysMem, MEM_FLOOR};

use crate::{put_dec, put_hex, puts};

static RAM_START: AtomicU64 = AtomicU64::new(0);
static RAM_LEN: AtomicU64 = AtomicU64::new(0);
static DTB_ADDR: AtomicU64 = AtomicU64::new(0);
static DTB_LEN: AtomicU64 = AtomicU64::new(0);
static mut SLOT: Option<Kernel> = None;
/// HEAPROW-INBOX-1c: the tasks this scene makes before the hand-off: the root task `boot_root_task` admits (every later task is retyped out of the root's untyped region, not a boot task).
pub(crate) const BOOTROOT_BOOT_TASKS: usize = 1;

/// Most frames one region may hold (64 MiB): the model arena's bookkeeping is per frame, so the image takes a bounded, still large, slice of each range (the x86 image's cap).
const REGION_CAP_FRAMES: u64 = 16384;
/// Most regions the kernel is built from.
const REGION_COUNT: usize = 2;

/// **The window onto the memory the kernel was given** (the arch layer's half of the F6/F7-g contract). A kernel built over REAL regions keeps the state of its objects (capability records, a CNode's
/// header and slots, notifications, scheduling contexts...) in the frames of those regions, through a [`PhysMem`] window the ARCH LAYER attaches; with none attached a nonzero write is REFUSED and
/// counted, so the root CNode read back EMPTY (HEAP-1 2a/2b moved the capability records into those frames: SYNTHYRION-A64-BOOT-FAIL on `bootroot-the-root-cnode-holds-exactly-...`). This image's MMU maps
/// RAM 1:1 at EL1, so the window is the identity over exactly the regions the kernel was handed: an access outside every region, or one that straddles a region's end, is REFUSED (never reaches
/// the machine), so a kernel bug cannot read or write the image, the heap or the device-tree blob through it.
struct RegionWindow {
    regions: [(u64, u64); REGION_COUNT],
    n: usize,
}

impl RegionWindow {
    /// Whether `[pa, pa + len)` lies inside ONE region (checked arithmetic: a range whose end does not fit is outside everything).
    fn covers(&self, pa: u64, len: u64) -> bool {
        let Some(end) = pa.checked_add(len) else { return false };
        self.regions.iter().take(self.n).any(|&(start, frames)| frames.checked_mul(4096).and_then(|b| start.checked_add(b)).is_some_and(|rend| pa >= start && end <= rend))
    }
}

impl PhysMem for RegionWindow {
    fn read_u64(&self, pa: u64) -> Option<u64> {
        if pa & 7 != 0 || !self.covers(pa, 8) {
            return None;
        }
        // SAFETY: CLASS 3 (identity window): the image maps RAM 1:1 and `pa` was checked 8-aligned and inside a region the kernel owns (never the image, the heap or the blob: they are reserved from every region).
        #[allow(unsafe_code)]
        Some(unsafe { core::ptr::read_volatile(pa as *const u64) })
    }
    fn read(&self, pa: u64, out: &mut [u8]) -> bool {
        if !self.covers(pa, out.len() as u64) {
            return false;
        }
        for (i, b) in out.iter_mut().enumerate() {
            #[allow(unsafe_code)]
            {
                // SAFETY: CLASS 3 (identity window): `pa + i` lies inside the region the whole range was checked against.
                *b = unsafe { core::ptr::read_volatile((pa as usize + i) as *const u8) };
            }
        }
        true
    }
    /// EPOCHS-WIRE-1: a STATELESS VIEW of physical memory, so a second view reaches the same words: the capability authority's epoch table is read and written through it (no new `unsafe`: it is a copy of this struct).
    fn sub_window(&self, _lo: u64, _len: u64) -> Option<alloc::boxed::Box<dyn PhysMem>> {
        Some(alloc::boxed::Box::new(RegionWindow { regions: self.regions, n: self.n }))
    }
    fn write(&mut self, pa: u64, data: &[u8]) -> bool {
        if !self.covers(pa, data.len() as u64) {
            return false;
        }
        if pa & 7 == 0 {
            if let Ok(w) = <[u8; 8]>::try_from(data) {
                // SAFETY: CLASS 3 (identity window): one aligned word inside a region the kernel owns (the object memory's own access).
                #[allow(unsafe_code)]
                unsafe {
                    core::ptr::write_volatile(pa as *mut u64, u64::from_le_bytes(w));
                }
                return true;
            }
        }
        for (i, b) in data.iter().enumerate() {
            // SAFETY: CLASS 3 (identity window): `pa + i` lies inside the region the whole range was checked against.
            #[allow(unsafe_code)]
            unsafe {
                core::ptr::write_volatile((pa as usize + i) as *mut u8, *b);
            }
        }
        true
    }
}

/// Remember what the device tree said (called once the blob parsed): the first RAM region and the blob's own extent.
pub fn note_memory(ram: (u64, u64), dtb: u64, dtb_len: u64) {
    RAM_START.store(ram.0, SeqCst);
    RAM_LEN.store(ram.1, SeqCst);
    DTB_ADDR.store(dtb, SeqCst);
    DTB_LEN.store(dtb_len, SeqCst);
}

fn check(name: &str, ok: bool, fails: &mut u32) {
    puts(name);
    if ok {
        puts(" PASS\n");
    } else {
        puts(" FAIL\n");
        *fails += 1;
    }
}

/// Run the unit; returns nothing, adds to `fails`.
#[allow(unsafe_code)]
pub fn run(fails: &mut u32) {
    crate::set_scenario("bootroot::boot_root_task");
    let ram = (RAM_START.load(SeqCst), RAM_LEN.load(SeqCst));
    let (dtb, dtb_len) = (DTB_ADDR.load(SeqCst), DTB_LEN.load(SeqCst));
    if ram.1 == 0 {
        check("A64-TEST bootroot-has-a-device-tree-memory-node", false, fails);
        return;
    }
    // the linker-script symbols `__heap_start` / `__heap_end` (declared once, in main.rs, for the allocator: this module reuses those declarations, so the image imports no new symbol): only their ADDRESSES are taken (no read of the statics, so no `unsafe`).
    let (heap_start, heap_end) = (core::ptr::addr_of!(crate::__heap_start) as usize as u64, core::ptr::addr_of!(crate::__heap_end) as usize as u64);
    // everything this image occupies: from the RAM base through the end of the heap (kernel, stack, heap, and the blob when the loader left it in that span), and the blob itself
    let Some(image_len) = heap_end.checked_sub(ram.0) else {
        check("A64-TEST bootmem-the-image-lies-inside-the-ram-of-the-device-tree", false, fails);
        return;
    };
    let image = (ram.0, image_len);
    // HEAP-1: the allocator's `.heap` section, named on its own as well: the image span above already covers it only because the linker places `.heap` below `__heap_end`, and "the heap is
    // not RAM the root task may own" must not rest on that ordering. The carve subtracts it explicitly and the clear-of check below reads it back.
    let Some(heap_len) = heap_end.checked_sub(heap_start) else {
        check("A64-TEST bootmem-the-heap-section-is-a-valid-span", false, fails);
        return;
    };
    let heap = (heap_start, heap_len);
    let reserved: [(u64, u64); 3] = [image, heap, (dtb, dtb_len)];
    #[cfg(feature = "plant_bootmem_unreserved")]
    let carve_reserved: &[(u64, u64)] = &[]; // PLANT: the carve is not told about the image, so a region lands on top of it
    #[cfg(feature = "plant_heap_unreserved")]
    let plant_heap_reserved = [(ram.0, heap_start.saturating_sub(ram.0)), (dtb, dtb_len)]; // PLANT (HEAP-1): the carve knows the kernel and the stack but NOT the heap: the root task is handed the allocator's memory
    #[cfg(feature = "plant_heap_unreserved")]
    let carve_reserved: &[(u64, u64)] = &plant_heap_reserved;
    #[cfg(not(any(feature = "plant_bootmem_unreserved", feature = "plant_heap_unreserved")))]
    let carve_reserved: &[(u64, u64)] = &reserved;
    let mut pieces = [(0u64, 0u64); 8];
    let Ok(n) = synthyrion_fdt::free_ranges(ram, carve_reserved, MEM_FLOOR, 4096, &mut pieces) else {
        check("A64-TEST bootmem-carve-of-the-device-tree-ram", false, fails);
        return;
    };
    // the two largest pieces, each capped, ascending (one frame more than the untyped size: the root CNode needs it)
    let mut ps: [(u64, u64); 8] = [(0, 0); 8];
    for i in 0..n {
        ps[i] = (pieces[i].0, pieces[i].1 / 4096);
    }
    ps[..n].sort_by(|a, b| b.1.cmp(&a.1));
    let take = n.min(REGION_COUNT);
    let mut regions = [(0u64, 0u64); REGION_COUNT];
    for i in 0..take {
        regions[i] = (ps[i].0, ps[i].1.min(REGION_CAP_FRAMES + 1));
    }
    regions[..take].sort_by_key(|r| r.0);
    puts("A64-BOOTMEM ram=");
    put_hex(ram.0);
    puts("+");
    put_hex(ram.1);
    puts(" reserved-image-end=");
    put_hex(heap_end);
    puts(" heap=");
    put_hex(heap_start);
    puts("+");
    put_hex(heap_len);
    puts(" regions=");
    put_dec(take as u64);
    for r in &regions[..take] {
        puts(" [");
        put_hex(r.0);
        puts(" frames=");
        put_dec(r.1);
        puts("]");
    }
    puts("\n");
    // SAFETY: single core, boot-time; the kernel is built INTO this static (a `Kernel` is about 51 KB: never a local).
    let slot = unsafe { &mut *core::ptr::addr_of_mut!(SLOT) };
    let (k, why) = Kernel::init_in_with_memory_or_model_reserve(slot, crate::authority::authority512(b"synt.aarch64.bootroot.task.0001"), &regions[..take], &reserved, BOOTROOT_BOOT_TASKS);
    let from_map = why.is_none();
    if let Some(e) = &why {
        // MODEL-FALLBACK-LOUD-1: a refused layout is named, never a silent model kernel
        puts(microkernel::MODEL_FALLBACK_TAG);
        puts(" bootroot: ");
        puts(e.reason());
        puts("
");
    }
    check("A64-TEST bootmem-the-kernel-owns-the-device-tree-regions (not the model arena)", from_map && take >= 1, fails);
    // the arch layer's half: the window the kernel keeps the state of its objects in (the capability records, the root CNode's header and slots). Attached BEFORE anything is created.
    // PLANT (feature `plant_bootroot_no_window`, with the kernel's `plant_boot_no_window_check`): the image attaches nothing and the kernel boots anyway: the defect of 2026-11-04 as it was,
    // convicted BY NAME by `bootroot-the-root-cnode-holds-exactly-what-the-information-declares FAIL` (proof script scenario `bootroot_no_window`).
    #[cfg(not(feature = "plant_bootroot_no_window"))]
    if from_map {
        let window = alloc::boxed::Box::new(RegionWindow { regions, n: take });
        let attached = k.attach_object_memory(window).is_ok();
        check("A64-TEST bootmem-the-object-memory-window-is-attached-over-exactly-the-kernels-regions", attached, fails);
        // F7 3b-3b-4: the table window over the same regions (a real-memory kernel REQUIRES one; set inside `attach_over`)
        let table_window = crate::tablewin::attach_over(k, from_map, &regions[..take].iter().map(|r| (r.0, r.1)).collect::<alloc::vec::Vec<_>>());
        check("A64-TEST bootmem-the-table-window-is-attached-over-exactly-the-kernels-regions", table_window, fails);
    }
    // untyped frames per region = the region's frames less the one the root CNode needs and, for the region that holds the kernel's share table, less its reserved frames (`microkernel::region_untyped_frames`); a region of no frames is refused, not rounded to zero
    let mut sizes_buf = [0usize; REGION_COUNT];
    for i in 0..take {
        match microkernel::region_untyped_frames_reserve(&regions[..take], i, BOOTROOT_BOOT_TASKS) {
            Some(f) => sizes_buf[i] = f,
            None => {
                check("A64-TEST bootmem-every-region-holds-at-least-the-frame-the-root-cnode-needs", false, fails);
                return;
            }
        }
    }
    let sizes = &sizes_buf[..take];
    let devices = [
        BootDevice { object: 0x0900_0000, rights: Rights::READ.union(Rights::WRITE) }, // the PL011
        BootDevice { object: 0x0800_0000, rights: Rights::READ },                      // the GIC distributor
        BootDevice { object: microkernel::IRQ_CONTROL_OBJECT, rights: Rights::WRITE }, // F18: the root task holds the IRQControl
    ];
    let Ok(rt) = k.boot_root_task(sizes, &devices, 6) else {
        check("A64-TEST bootroot-boot_root_task-admits-the-root", false, fails);
        return;
    };
    let rb = k.boot_readback(&rt);
    puts("A64-BOOTROOT root=");
    put_dec(rt.info.root_task);
    puts(" untyped=");
    put_dec(rt.info.untyped.len() as u64);
    puts(" devices=");
    put_dec(rt.info.devices.len() as u64);
    puts(" first_free=");
    put_dec(rt.info.first_free as u64);
    puts("\n");
    check("A64-TEST bootroot-exactly-one-task-is-admitted", rb.only_task, fails);
    check("A64-TEST bootroot-the-root-task-is-a-frame-row-not-a-heap-row (the boot-task reserve holds it)", k.task_rows_by_home().0 == 0, fails);
    check("A64-TEST bootroot-the-boot-information-validates-and-round-trips", rb.info_valid && microkernel::BootInfo::decode(&rt.info.encode()).as_ref() == Ok(&rt.info), fails);
    check("A64-TEST bootroot-the-root-cnode-holds-exactly-what-the-information-declares", rb.caps_ok, fails);
    // every untyped region lies inside the device tree's RAM and clear of what this image occupies and of the blob
    // spans as (start, end) with checked arithmetic: a span or range whose end does not fit is outside everything (None), never wrapped into the middle of memory
    let span = |u: &microkernel::UntypedDesc| (u64::try_from(u.frames).ok().and_then(|f| f.checked_mul(4096)).and_then(|b| u.phys.checked_add(b))).map(|e| (u.phys, e));
    let ram_end = ram.0.checked_add(ram.1);
    let inside = !rt.info.untyped.is_empty() && ram_end.is_some_and(|re| rt.info.untyped.iter().all(|u| span(u).is_some_and(|(s, e)| s >= ram.0 && e <= re)));
    let clear = rt.info.untyped.iter().all(|u| {
        span(u).is_some_and(|(us, ue)| reserved.iter().all(|&(s, l)| s.checked_add(l).is_some_and(|re| ue <= s || re <= us)))
    });
    check("A64-TEST bootmem-every-untyped-region-lies-inside-the-ram-of-the-device-tree", inside, fails);
    check("A64-TEST bootmem-every-untyped-region-is-clear-of-the-image-and-the-device-tree-blob", clear, fails);
    // HEAP-1: and clear of the allocator's own memory, on its own line so the plant that forgets the heap is convicted BY NAME
    let clear_of_heap = rt.info.untyped.iter().all(|u| span(u).is_some_and(|(us, ue)| heap.0.checked_add(heap.1).is_some_and(|he| ue <= heap.0 || he <= us)));
    check("A64-TEST bootmem-every-untyped-region-is-clear-of-the-allocator-heap", clear_of_heap, fails);
    // the second task is made BY THE ROOT'S AUTHORITY, then object creation is sealed
    let second = rt.untyped.first().and_then(|ut| k.retype(ut, microkernel::RetypeKind::Task, 1).ok()).and_then(|v| v.first().and_then(|c| k.retyped_task_id(c)));
    let admitted = second.is_some_and(|t| k.admit_task_object(&rt.spawn, t, false).is_ok());
    check("A64-TEST bootroot-the-second-task-is-retyped-out-of-the-roots-untyped-and-admitted-with-the-spawn-authority", admitted, fails);
    let sealed = k.seal_object_creation(&rt.spawn).is_ok() && k.object_creation_sealed();
    #[allow(deprecated)]
    let open_spawn_refused = k.spawn() == microkernel::NO_TASK;
    check("A64-TEST bootroot-object-creation-is-sealed-and-the-ungated-spawn-is-refused", sealed && open_spawn_refused, fails);
    // F18: the boot then seals the generic interrupt-line mint (only for a root that was given the IRQControl); read back, not assumed
    let irq_sealed = k.seal_irq_after_boot(&rt).is_ok() && !k.sealed_irq_cap(9, Rights::WRITE).allows(Rights::WRITE);
    check("A64-TEST bootroot-the-interrupt-line-mint-is-sealed-after-the-root-was-given-the-irqcontrol", irq_sealed, fails);
}
