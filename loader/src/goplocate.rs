// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! UEFI Graphics Output Protocol: locate it and read the current mode. ONE copy, shared by the full loader (`gfx.rs` re-exports it as `locate_gop` / `GopInfo`)
//! and the lean release loader (`fbverdict.rs`). It stands alone (no `use super::*`) so the lean root can include it by path.
//!
//! GOP must be located via LocateProtocol BEFORE ExitBootServices (a boot-service call); the framebuffer address it hands back is memory-mapped I/O that stays valid and
//! writable after the exit, so the drawing runs standalone.
#![allow(unsafe_code)]

/// EFI_GRAPHICS_OUTPUT_PROTOCOL {9042a9de-23dc-4a38-96fb-7aded080516a}, laid out as an EFI_GUID (u32, u16, u16, [u8; 8]), little-endian.
const GOP_GUID: [u8; 16] = [0xDE, 0xA9, 0x42, 0x90, 0xDC, 0x23, 0x38, 0x4A, 0x96, 0xFB, 0x7A, 0xDE, 0xD0, 0x80, 0x51, 0x6A];

/// The current display mode: enough to draw straight into the framebuffer and to pack pixels correctly for this firmware's native channel order.
#[derive(Clone, Copy)]
pub(crate) struct GopInfo {
    pub(crate) width: u32,
    pub(crate) height: u32,
    pub(crate) pixels_per_scan_line: u32,
    pub(crate) pixel_format: u32,
    pub(crate) fb_base: u64,
    pub(crate) fb_size: usize,
    /// `EFI_GRAPHICS_OUTPUT_PROTOCOL_MODE.Mode` / `.MaxMode` -- which of how many modes is current. Read for the KR2 record only: nothing here switches modes.
    #[allow(dead_code)]
    pub(crate) mode: u32,
    #[allow(dead_code)]
    pub(crate) max_mode: u32,
    /// `MODE_INFORMATION.PixelInformation` (Red, Green, Blue, Reserved masks) -- meaningful only for `PixelBitMask` (2).
    #[allow(dead_code)]
    pub(crate) masks: [u32; 4],
}

/// Locate GOP and read its current mode. Offsets (UEFI spec): BootServices.LocateProtocol @320; EFI_GRAPHICS_OUTPUT_PROTOCOL.Mode @24; MODE.Info @8 / .FrameBufferBase @24 /
/// .FrameBufferSize @32; MODE_INFORMATION.HorizontalResolution @4 / .VerticalResolution @8 / .PixelFormat @12 / .PixelsPerScanLine @32; MaxMode @0, Mode @4 of the MODE;
/// PixelInformation @16.
///
/// # Safety
/// The caller must pass the live `EFI_SYSTEM_TABLE` pointer this image was handed by firmware, and must not yet have called `ExitBootServices`. Neither is visible from here:
/// a system table is a bare `*mut c_void` with no tag, and boot-services validity is a property of when this runs. What that buys is the `+96` dereference for
/// `BootServices` and a `transmute` of the word at `+320` into a `LocateProtocol` fn pointer AND A CALL THROUGH IT -- a stale table turns that into a jump to whatever integer
/// sat there. Every other pointer read out of the firmware's tables IS checked: `bs`, `gop`, `mode`, `info` and the function word are each tested for null.
///
/// Guarantor: the caller, `efi_main` of either loader, passing the `systab` argument of its own `efiapi` entry point before `exit_uefi`.
pub(crate) unsafe fn locate(systab: *mut core::ffi::c_void) -> Option<GopInfo> {
    type LocateProtocol = extern "efiapi" fn(*const [u8; 16], *mut core::ffi::c_void, *mut *mut core::ffi::c_void) -> usize;
    if systab.is_null() {
        return None;
    }
    let bs = core::ptr::read_unaligned((systab as *const u8).add(96) as *const *const u8); // EFI_SYSTEM_TABLE.BootServices
    if bs.is_null() {
        return None;
    }
    let f_ptr = core::ptr::read_unaligned(bs.add(320) as *const usize);
    if f_ptr == 0 {
        return None;
    }
    let locate_protocol: LocateProtocol = core::mem::transmute(f_ptr);
    let mut gop: *mut core::ffi::c_void = core::ptr::null_mut();
    if locate_protocol(&GOP_GUID, core::ptr::null_mut(), &mut gop) != 0 || gop.is_null() {
        return None; // no GOP on this platform/build (e.g. serial-only QEMU config)
    }
    let mode = core::ptr::read_unaligned((gop as *const u8).add(24) as *const *const u8); // GOP.Mode
    if mode.is_null() {
        return None;
    }
    let info = core::ptr::read_unaligned(mode.add(8) as *const *const u8); // Mode.Info
    if info.is_null() {
        return None;
    }
    Some(GopInfo {
        width: core::ptr::read_unaligned(info.add(4) as *const u32),
        height: core::ptr::read_unaligned(info.add(8) as *const u32),
        pixel_format: core::ptr::read_unaligned(info.add(12) as *const u32),
        pixels_per_scan_line: core::ptr::read_unaligned(info.add(32) as *const u32),
        fb_base: core::ptr::read_unaligned(mode.add(24) as *const u64),
        fb_size: core::ptr::read_unaligned(mode.add(32) as *const usize),
        max_mode: core::ptr::read_unaligned(mode as *const u32),
        mode: core::ptr::read_unaligned(mode.add(4) as *const u32),
        masks: [core::ptr::read_unaligned(info.add(16) as *const u32), core::ptr::read_unaligned(info.add(20) as *const u32), core::ptr::read_unaligned(info.add(24) as *const u32), core::ptr::read_unaligned(info.add(28) as *const u32)],
    })
}
