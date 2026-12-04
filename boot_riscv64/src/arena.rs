// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **ARCH-ARENA-1: the scene kernels of this image run on an arena sized for what they use, not on the 256 MiB model default** (the KERNEL-firmware-HEAP-1 rule, for the foreign-arch images). Every default-arena
//! kernel costs about 6 MiB of image heap (a 2.5 MiB frame table and a 1.9 MiB links / owner / directory table, each rounded up to a power-of-two block by this image's size-class allocator), and the image keeps
//! several kernels alive at once, so five of them did not fit the 32 MiB heap (allocation failure after the smp timer check on riscv64, in `user::smp` on aarch32).
//! The arena of a scene kernel is the next 64-frame multiple of TWICE the measured use of its scenes, plus the boot-task reserve; the scenes REFUSE BY NAME when their use exceeds half of it ([`close`]).
use microkernel::{boot_reserve_frames, Kernel};

/// The arena of a scene kernel: `used` is the measured end-of-scene use (the kernel's own frames and the scene's objects, the boot-task reserve NOT counted). A plant shrinks it below the use.
pub(crate) const fn arena_frames(used: usize, boot_tasks: usize) -> usize {
    if cfg!(feature = "plant_arena_too_small") {
        return 8_usize.saturating_add(boot_reserve_frames(boot_tasks));
    }
    used.saturating_mul(2).next_multiple_of(64).saturating_add(boot_reserve_frames(boot_tasks))
}

/// Report the measured use of the scenes that ran on `k` and REFUSE BY NAME when it exceeds half of the scene part of the arena. `None` (nothing was built yet) is fine.
pub(crate) fn close(k: Option<&Kernel>, who: &str, boot_tasks: usize) {
    let Some(k) = k else { return };
    let reserve = boot_reserve_frames(boot_tasks);
    let used = k.frames_in_use().saturating_sub(reserve);
    let part = k.frames_total().saturating_sub(reserve);
    crate::puts("RV64-ARENA ");
    crate::puts(who);
    crate::puts(" used=");
    crate::put_dec(used as u64);
    crate::puts(" of=");
    crate::put_dec(part as u64);
    crate::puts("\n");
    if used.saturating_mul(2) > part {
        crate::puts("RV64-TEST arena-holds-the-scenes-with-half-to-spare (");
        crate::puts(who);
        crate::puts(") FAIL\n");
        panic!("ARENA-TOO-SMALL: the scene arena is too small for its own scenes");
    }
}
