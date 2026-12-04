// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The lean release loader's verdict on the SCREEN, after ExitBootServices (RELEASE-BOOT-1: "PASS/FAIL on the serial port and the firmware text console").
//!
//! Why not `ConOut->OutputString`: after `ExitBootServices` the firmware's console memory is boot-services data, and the self-test's own frames are drawn from exactly that memory
//! (`frame_is_usable_ram` counts it as free once the map is recorded). The first lean QEMU run called the kept `OutputString` pointer after the scenes and jumped to 0xB0000.
//! The GOP framebuffer is device memory that stays valid after the exit (the firmware console draws into the same pixels), so the verdict is drawn there directly: the
//! pointer, geometry and pixel order are read from the Graphics Output Protocol BEFORE the exit and copied; nothing here touches firmware afterwards.
//!
//! The text is the 5x7 glyph table of `synthyrion_font` (zero dependencies, safe), magnified. Every store is bounded by the framebuffer size the firmware reported.
#![allow(unsafe_code)]

/// What the firmware reported about the current graphics mode, copied before the exit.
#[derive(Clone, Copy)]
pub(crate) struct Fb {
    base: u64,
    size: usize,
    width: usize,
    height: usize,
    stride: usize,
    /// PixelFormat 1 = BGR (blue in the low byte); 0 = RGB.
    bgr: bool,
}

/// Locate GOP (the shared `goplocate::locate`) and keep what the banner needs. `None` when there is no GOP, or the mode is not a 32-bit RGB/BGR linear one (BitMask and BltOnly
/// are refused, never guessed) or the aperture does not hold the whole mode.
///
/// # Safety
/// As `goplocate::locate`: `systab` is the live `EFI_SYSTEM_TABLE` this image was entered with and boot services are not yet exited (the caller is `efi_main`, before `exit_uefi`).
pub(crate) unsafe fn locate(systab: *mut core::ffi::c_void) -> Option<Fb> {
    let g = crate::goplocate::locate(systab)?;
    if g.pixel_format > 1 {
        return None;
    }
    let fb = Fb { base: g.fb_base, size: g.fb_size, width: g.width as usize, height: g.height as usize, stride: g.pixels_per_scan_line as usize, bgr: g.pixel_format == 1 };
    let need = fb.stride.checked_mul(fb.height)?.checked_mul(4)?;
    if fb.base == 0 || fb.width == 0 || fb.height == 0 || fb.stride < fb.width || need > fb.size {
        return None;
    }
    Some(fb)
}

impl Fb {
    fn px(&self, r: u8, g: u8, b: u8) -> u32 {
        if self.bgr { (r as u32) << 16 | (g as u32) << 8 | b as u32 } else { (b as u32) << 16 | (g as u32) << 8 | r as u32 }
    }

    /// One bounded store. A coordinate outside the mode is skipped.
    fn put(&self, x: usize, y: usize, v: u32) {
        if x >= self.width || y >= self.height {
            return;
        }
        let off = (y * self.stride + x) * 4;
        if off + 4 > self.size {
            return;
        }
        // SAFETY: `off + 4 <= size`, the aperture the firmware reported for this mode; it is device memory that stays mapped after ExitBootServices.
        unsafe { core::ptr::write_volatile((self.base as *mut u8).add(off) as *mut u32, v) };
    }

    /// Draw `lines` in a solid banner at the top-left: green when `pass`, red otherwise, white text magnified `SCALE` times.
    pub(crate) fn banner(&self, lines: &[&str], pass: bool) {
        const SCALE: usize = 3;
        const PAD: usize = 8;
        let cell_w = (synthyrion_font::GLYPH_WIDTH + 1) * SCALE;
        let cell_h = (synthyrion_font::GLYPH_HEIGHT + 1) * SCALE;
        let longest = lines.iter().map(|l| l.len()).max().unwrap_or(0);
        let (bw, bh) = (longest * cell_w + 2 * PAD, lines.len() * cell_h + 2 * PAD);
        let bg = if pass { self.px(0, 110, 0) } else { self.px(170, 0, 0) };
        let fg = self.px(255, 255, 255);
        for y in 0..bh {
            for x in 0..bw {
                self.put(x, y, bg);
            }
        }
        for (row, line) in lines.iter().enumerate() {
            for (col, ch) in line.bytes().enumerate() {
                let (ox, oy) = (PAD + col * cell_w, PAD + row * cell_h);
                synthyrion_font::for_each_scaled_pixel(ch, SCALE, |dx, dy, on| {
                    if on {
                        self.put(ox + dx, oy + dy, fg);
                    }
                });
            }
        }
    }
}
