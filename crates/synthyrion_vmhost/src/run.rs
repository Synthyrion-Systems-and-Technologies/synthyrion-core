// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! The run loop, in ONE place. [`ExitLoop::on_exit`] is the loop body: count the exit, let the VMM decide, back a requested page, apply the exit limit. It is the code that runs
//! in BOTH shapes of driver:
//!
//! * the PULL shape -- [`run`], which calls [`Vcpu::enter`] and then `on_exit` (the host tests' scripted guest);
//! * the PUSH shape -- the hardware loop of `synthyrion_hal::vmx_vcpu_run`, which calls a closure at each exit; that closure calls `on_exit` (the boot_uefi `vmhost_scene`, the VM).
//!
//! So the verdicts the host tests cover are the verdicts that run on the VCPU object (F27a U2: no second copy of the loop).

use crate::vmm::{ExitCtx, GuestExit, StopReason, Verdict, Vmm};

/// Backs guest-physical pages for the VMM: the kernel's `ept_map` against a frame capability on the real path.
pub trait PageHost {
    /// Back guest-physical page `gpa` with a frame the VMM may map. `false`: no frame (the guest is stopped).
    fn map_page(&mut self, gpa: u64) -> bool;
}

/// One virtual CPU as the PULL driver sees it.
pub trait Vcpu: PageHost {
    /// Run the guest from `ctx` until its next exit. `None`: the VCPU cannot be entered (dead, or the hardware refused).
    fn enter(&mut self, ctx: &ExitCtx) -> Option<(GuestExit, ExitCtx)>;
}

/// How a run ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunEnd {
    Halted,
    Stopped(StopReason),
    /// `Vcpu::enter` returned `None`.
    EntryFailed,
    /// `PageHost::map_page` returned `false`.
    OutOfFrames,
    /// The guest took `max_exits` exits without halting.
    ExitLimit,
}

/// What the driver does after an exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Re-enter the guest with the (updated) context.
    Resume,
    End(RunEnd),
}

/// The loop's state: how many exits so far, and the limit.
#[derive(Clone, Copy, Debug)]
pub struct ExitLoop {
    taken: u64,
    max: u64,
}

impl ExitLoop {
    pub fn new(max_exits: u64) -> ExitLoop {
        ExitLoop { taken: 0, max: max_exits }
    }

    pub fn taken(&self) -> u64 {
        self.taken
    }

    /// Handle one exit: the loop body shared by every driver.
    pub fn on_exit(&mut self, vmm: &mut Vmm, host: &mut dyn PageHost, exit: GuestExit, ctx: &mut ExitCtx) -> Step {
        self.taken = self.taken.saturating_add(1);
        match vmm.handle(exit, ctx) {
            Verdict::Resume => {}
            Verdict::Halted => return Step::End(RunEnd::Halted),
            Verdict::MapPage { gpa } => {
                if !host.map_page(gpa) {
                    return Step::End(RunEnd::OutOfFrames);
                }
            }
            Verdict::Stop(why) => return Step::End(RunEnd::Stopped(why)),
        }
        if self.taken >= self.max {
            return Step::End(RunEnd::ExitLimit);
        }
        Step::Resume
    }
}

/// The PULL driver: run `vcpu` from `start` under `vmm`, for at most `max_exits` exits. Returns how it ended and the guest context at that point.
pub fn run<V: Vcpu>(vmm: &mut Vmm, vcpu: &mut V, start: ExitCtx, max_exits: u64) -> (RunEnd, ExitCtx) {
    let mut lp = ExitLoop::new(max_exits);
    let mut ctx = start;
    loop {
        let Some((exit, at_exit)) = vcpu.enter(&ctx) else { return (RunEnd::EntryFailed, ctx) };
        ctx = at_exit;
        if let Step::End(end) = lp.on_exit(vmm, vcpu, exit, &mut ctx) {
            return (end, ctx);
        }
    }
}

/// A closure is a page host: the push-shaped drivers (the boot_uefi scene's hardware-loop callback) back pages with the kernel's `ept_map` through one.
impl<F: FnMut(u64) -> bool> PageHost for F {
    fn map_page(&mut self, gpa: u64) -> bool {
        self(gpa)
    }
}
