// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **IO SPACES AS SYSTEM CALLS** (F10, lane B0-FS, 2026-10-23; owner ruling IOMMU-TITAN-1). The ABI rows 93..=98 of `synthyrion_abi::def::CALLS`
//! (`iospace_create`, `iospace_attach_device`, `iospace_map`, `iospace_unmap`, `iospace_invalidate`, `iospace_destroy`) and the kernel side that answers them.
//!
//! Like every kernel-gate call of the ABI table, the semantics are the typed kernel methods (`Kernel::iospace_*`, each of which checks the capability it is given:
//! genuine, the right kind, the right rights, the right object); this module is the DECODE between the trap's registers and those methods. The arch layer that owns
//! the trap reads the caller's memory (it holds the pointers), so it hands over what the registers carry, already decoded: the presented capability (`rdi`), the
//! capability an argument names through a `*_cap_ptr` (read from the caller's memory by the arch layer), and the four argument words. This function:
//!
//! * accepts only the six selectors (their numbers are pinned to the ONE ABI definition by `tests/iospace_syscalls.rs`); a selector of another row, or of no row, is
//!   `INVALID`, never a different call;
//! * range-checks every word before it becomes a typed argument (a `devid` above `0xFFFF` is `INVALID`, not silently truncated onto another device; `write` is 0
//!   or 1);
//! * refuses a call whose capability argument is absent (`INVALID`, never "use the presented capability instead");
//! * hands the capabilities to the typed method UNCHANGED, which is where authority is decided: a forged, foreign, wrong-kind or under-righted capability is
//!   `DENIED` there, so this decoder cannot grant what the kernel would refuse;
//! * maps `IoError` to the status words of the table, one word per cause.
//!
//! What this does NOT do: there is no trap vector that carries these selectors yet (the rows are `Defined`, like the rest of the kernel gate), so a user task cannot
//! reach this function until the arch layer wires it; and the capability pointers are the arch layer's to read. The IOMMU authority itself is held only by the root
//! task and is never minted outside the boot (`IoError::Denied` for anything else).
use synthyrion_abi::def::status;
use synthyrion_capauth::SealedCap;

use crate::iospace::IoError;
use crate::Kernel;

/// `iospace_create`'s selector in [`def::CALLS`].
pub const SYS_IOSPACE_CREATE: u32 = 93;
/// `iospace_attach_device`.
pub const SYS_IOSPACE_ATTACH_DEVICE: u32 = 94;
/// `iospace_map`.
pub const SYS_IOSPACE_MAP: u32 = 95;
/// `iospace_unmap`.
pub const SYS_IOSPACE_UNMAP: u32 = 96;
/// `iospace_invalidate`.
pub const SYS_IOSPACE_INVALIDATE: u32 = 97;
/// `iospace_destroy`.
pub const SYS_IOSPACE_DESTROY: u32 = 98;

/// One IO-space call as the arch layer decoded it from the trap.
#[derive(Clone, Copy, Debug)]
pub struct IoCall<'a> {
    /// `rax`: the selector.
    pub selector: u32,
    /// `rdi`: the presented capability (the IOMMU authority for `iospace_create`, the IO-space capability for every other call).
    pub cap: &'a SealedCap,
    /// The capability an argument names through its `*_cap_ptr` (the IOMMU authority for attach and destroy, the frame for map), read from the caller's memory by the
    /// arch layer; `None` when the caller supplied none.
    pub arg_cap: Option<&'a SealedCap>,
    /// `rsi, rdx, r10, r8`: the argument words, in the order of the call's row (a `*_cap_ptr` word is the arch layer's: it has read the capability into `arg_cap`).
    pub args: [u64; 4],
}

/// What the arch layer writes back: `rax` = `status`, `rdx` = `value`, and, for `iospace_create`, `cap` is written at the caller's `out_ptr`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IoReply {
    pub status: u64,
    pub value: u64,
    pub cap: Option<SealedCap>,
}

impl IoReply {
    fn refused(status: u64) -> Self {
        IoReply { status, value: 0, cap: None }
    }

    fn from_result(r: Result<(), IoError>) -> Self {
        match r {
            Ok(()) => IoReply { status: status::OK, value: 0, cap: None },
            Err(e) => Self::refused(e.status()),
        }
    }
}

impl IoError {
    /// The status word (`synthyrion_abi::def::status`) of a refusal: one word per cause.
    pub const fn status(self) -> u64 {
        match self {
            IoError::NoIommu => status::NO_IOMMU,
            IoError::Denied => status::DENIED,
            IoError::Invalid => status::INVALID,
            IoError::Conflict => status::ALREADY_MAPPED,
            IoError::NotMapped => status::UNMAPPED,
            IoError::Busy => status::BUSY,
            IoError::WriteXorExecute => status::WRITE_EXECUTE,
            IoError::Exhausted => status::EXHAUSTED,
            // the gate has no install call for IO tables yet (the holder installs them through the typed method): the table is not there, which the caller sees as an invalid request
            IoError::MissingLevel => status::INVALID,
            IoError::Hardware => status::HARDWARE,
            IoError::Cs(_) => status::DENIED,
        }
    }
}

impl Kernel {
    /// **Answer one IO-space system call.** See the module documentation for what is decoded here and what the typed kernel methods decide.
    pub fn syscall_iospace(&mut self, call: IoCall<'_>) -> IoReply {
        // only the six IO-space selectors; every other selector (a row of another call, one that is no row at all) is INVALID and reaches nothing
        match call.selector {
            SYS_IOSPACE_CREATE => match self.iospace_create(call.cap) {
                Ok(space) => IoReply { status: status::OK, value: 0, cap: Some(space) },
                Err(e) => IoReply::refused(e.status()),
            },
            SYS_IOSPACE_ATTACH_DEVICE => {
                let Some(auth) = call.arg_cap else { return IoReply::refused(status::INVALID) };
                if call.args[0] > u16::MAX as u64 {
                    return IoReply::refused(status::INVALID); // not a bus/devfn: never truncated onto another device
                }
                IoReply::from_result(self.iospace_attach_device(call.cap, auth, call.args[0] as u16))
            }
            SYS_IOSPACE_MAP => {
                let Some(frame) = call.arg_cap else { return IoReply::refused(status::INVALID) };
                let write = match call.args[2] {
                    0 => false,
                    1 => true,
                    _ => return IoReply::refused(status::INVALID),
                };
                IoReply::from_result(self.iospace_map(call.cap, frame, call.args[0], write))
            }
            SYS_IOSPACE_UNMAP => IoReply::from_result(self.iospace_unmap(call.cap, call.args[0])),
            SYS_IOSPACE_INVALIDATE => IoReply::from_result(self.iospace_invalidate(call.cap)),
            SYS_IOSPACE_DESTROY => {
                let Some(auth) = call.arg_cap else { return IoReply::refused(status::INVALID) };
                IoReply::from_result(self.iospace_destroy(call.cap, auth))
            }
            _ => IoReply::refused(status::INVALID),
        }
    }
}
