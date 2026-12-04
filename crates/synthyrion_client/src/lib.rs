// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **`synthyrion_client`: the Rust client of the SYNTHYRION kernel ABI** (KERNEL-API-1 / B21).
//!
//! `generated.rs` is produced by `synthyrion_abigen` from the one ABI definition (`synthyrion_abi::def`): selector constants per gate (`sel_kernel::SEND`, `sel_domain::PORT_IN`) and one
//! typed wrapper per call (`domain::port_in(&mut t, port, width)`, `kernel::send(&mut t, cap, msg)`), each building the register image the definition fixes and handing it to a
//! TRANSPORT. A transport is the thing that actually traps; it lives with its host (the domain runtime `synthyrion_domrt` owns the `int 0x81` instruction and implements `DomainTransport`), and a test or an emulator supplies its own. The kernel gate has no trap
//! vector wired yet -- its selectors and conventions are fixed in the definition so the vector can be wired without renumbering.
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`: this crate never executes a trap itself.
#![no_std]
#![forbid(unsafe_code)]

pub mod generated;
pub use generated::*;

/// What a gate does with one call: the selector and five argument registers in, `[rax, rdx]` out.
pub trait KernelTransport {
    fn invoke(&mut self, selector: u32, regs: [u64; 5]) -> [u64; 2];
}

/// The domain gate (`int 0x81`): `rax` = selector, `rdi, rsi, rdx, r10` = the first four registers; the result is `rax` (REFUSED when refused), `rdx` is 0.
pub trait DomainTransport {
    fn invoke(&mut self, selector: u32, regs: [u64; 5]) -> [u64; 2];
}

/// Did a domain-gate call return the refusal word?
pub fn refused(rax: u64) -> bool {
    rax == synthyrion_abi::def::REFUSED
}
