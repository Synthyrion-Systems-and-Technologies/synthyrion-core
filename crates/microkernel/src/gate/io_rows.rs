// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **The I/O-port rows (110-113, F19) and the IO-space rows (93-98, F20) of the kernel gate** (lane KERNEL-IOMMU, 2026-10-25). They are the existing `Kernel::cs_ioport_*` and `Kernel::cs_iospace_*`
//! methods behind ABI 2.0 presentation, and nothing else: `serve` hands the selector to [`Kernel::serve_io_rows`], one contiguous block (so another lane's arms in `serve` do not collide with it).
//!
//! **How a capability arrives.** `rdi` is a `cptr` in the CALLER'S OWN CSpace at `r9` bits (depth); every capability-valued argument of the same call (the IOMMU authority, the frame) is a `cptr` at that
//! depth. The methods resolve the slot, check its kind, its object and its rights, and refuse with a named cause; a capability a call CREATES (`iospace_create`, `ioport_issue`) is installed in the empty
//! slot the caller names, never written out as bytes.
//!
//! **The kernel decides, the arch layer acts.** `ioport_in` / `ioport_out` touch no port: an allowed access comes back as [`After::Port`] for the arch layer to perform (and, for an `in`, to put the word it read
//! in `rdx`); a refusal returns to the caller with NO access. Every narrowing of a register word is `try_from` with an explicit `INVALID`: a port, a width, a device id, a value or a rights word is never
//! truncated onto another one.
use super::*;

/// The gate's answer for an IO-space call: a pointer that does not resolve is the gate's lookup status (as every `cs_*` call), every other refusal is the IO-space status word.
fn io_ret(r: Result<(), IoError>) -> GateReturn {
    match r {
        Ok(()) => ret(st::OK, 0),
        Err(IoError::Cs(e)) => ret(lookup_status(e), 0),
        Err(e) => ret(e.status(), 0),
    }
}

/// The same for the I/O-port calls that return nothing.
fn port_ret(r: Result<(), IoPortError>) -> GateReturn {
    match r {
        Ok(()) => ret(st::OK, 0),
        Err(IoPortError::Cs(e)) => ret(lookup_status(e), 0),
        Err(e) => ret(e.status(), 0),
    }
}

/// `ioport_in` / `ioport_out`: an allowed access is handed to the arch layer in [`After::Port`]; a refusal returns to the caller and carries no access.
fn port_access_ret(r: Result<PortAccess, IoPortError>) -> GateReturn {
    match r {
        Ok(a) => GateReturn { status: st::OK, value: 0, after: After::Port(a) },
        Err(IoPortError::Cs(e)) => ret(lookup_status(e), 0),
        Err(e) => ret(e.status(), 0),
    }
}

impl Kernel {
    /// Serve rows 93-98 and 110-113. `caller` is the task whose CSpace resolves every address (never a number from the register image).
    pub(super) fn serve_io_rows(&mut self, caller: u64, call: &GateCall) -> GateReturn {
        // a depth outside 1 ..= 64 is the caller's arithmetic being wrong; refused BEFORE the narrowing to u8 (257 would otherwise wrap to 1)
        if call.depth == 0 || call.depth > 64 {
            return ret(st::INVALID, 0);
        }
        let d = call.depth as u8;
        let (cptr, a) = (call.cptr, call.args);
        match call.selector {
            // iospace_create(dest_cptr): the IOMMU authority at rdi.
            93 => io_ret(self.cs_iospace_create(caller, (cptr, d), (a[0], d))),
            // iospace_attach_device(devid, auth_cptr): the space at rdi.
            94 => {
                let Ok(devid) = u16::try_from(a[0]) else { return ret(st::INVALID, 0) };
                io_ret(self.cs_iospace_attach_device(caller, (cptr, d), (a[1], d), devid))
            }
            // iospace_map(iova, frame_cptr, write): the space at rdi; write is 0 or 1.
            95 => {
                let write = match a[2] {
                    0 => false,
                    1 => true,
                    _ => return ret(st::INVALID, 0),
                };
                io_ret(self.cs_iospace_map(caller, (cptr, d), (a[1], d), a[0], write))
            }
            // iospace_unmap(iova): the space at rdi.
            96 => io_ret(self.cs_iospace_unmap(caller, (cptr, d), a[0])),
            // iospace_invalidate(): the space at rdi.
            97 => io_ret(self.cs_iospace_invalidate(caller, (cptr, d))),
            // iospace_destroy(auth_cptr): the space at rdi.
            98 => io_ret(self.cs_iospace_destroy(caller, (cptr, d), (a[0], d))),
            // ioport_issue(first, last, rights, dest_cptr): the IOPortControl at rdi.
            110 => {
                let (Ok(first), Ok(last)) = (u16::try_from(a[0]), u16::try_from(a[1])) else { return ret(st::INVALID, 0) };
                let Some(rights) = rights_mask(a[2]) else { return ret(st::INVALID, 0) };
                port_ret(self.cs_ioport_issue(caller, (cptr, d), first, last, rights, (a[3], d)))
            }
            // ioport_in(port, width): the IOPort at rdi. An allowed access is performed by the ARCH LAYER (After::Port); a refusal performs nothing.
            111 => {
                let (Ok(port), Ok(width)) = (u16::try_from(a[0]), u8::try_from(a[1])) else { return ret(st::INVALID, 0) };
                port_access_ret(self.cs_ioport_in(caller, (cptr, d), port, width))
            }
            // ioport_out(port, width, value): the IOPort at rdi.
            112 => {
                let (Ok(port), Ok(width), Ok(value)) = (u16::try_from(a[0]), u8::try_from(a[1]), u32::try_from(a[2])) else { return ret(st::INVALID, 0) };
                port_access_ret(self.cs_ioport_out(caller, (cptr, d), port, width, value))
            }
            // ioport_revoke(port): the IOPortControl at rdi.
            113 => {
                let Ok(port) = u16::try_from(a[0]) else { return ret(st::INVALID, 0) };
                port_ret(self.cs_ioport_revoke(caller, (cptr, d), port))
            }
            _ => ret(st::NOT_WIRED, 0),
        }
    }
}
