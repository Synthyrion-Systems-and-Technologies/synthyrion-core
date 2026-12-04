// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **SYNTHYRION'S USER-LEVEL VMM (F27a / B20, HYPERVISOR-PLACE-1).** The kernel holds only the VCPU object, the EPT objects and the VM-exit-as-message path; everything a guest
//! needs beyond that is HERE, outside the kernel: guest memory, the port-I/O bus, device models and the exit dispatch. First-party, written from the Intel SDM (exit
//! qualifications, CPUID) and the 16550 datasheet; no source is ported (6a: facts, not expression), and no third-party VMM crate is used (FIRST-PARTY-SANDBOX-1).
//!
//! Layout: [`mem`] guest RAM behind a trait; [`bus`] the port-I/O bus; [`uart`] the 16550; [`vmm`] the exit dispatch (`Vmm::handle`); [`run`] the run loop over a
//! [`run::Vcpu`], which is the kernel's VCPU object on the real path and a scripted guest in the host tests.
//!
//! `no_std` + `alloc`, `forbid(unsafe_code)`: the VMM is ordinary checked Rust. Arithmetic on guest-controlled values (addresses, lengths, RIP) is `checked_*` and REFUSES.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod acpi;
pub mod ata;
pub mod apic_platform;
pub mod bus;
pub mod btiprobe;
pub mod cmos;
pub mod firmware;
pub mod ioapic;
pub mod lapic;
pub mod linux;
pub mod mem;
pub mod msix;
pub mod netsim;
pub mod pci;
pub mod pic;
pub mod pit;
pub mod gatevmm;
pub mod run;
pub mod timemodel;
pub mod uart;
pub mod virtio_blk;
pub mod virtio_console;
pub mod virtio_modern;
pub mod virtio_net;
pub mod virtio_pci;
pub mod virtq;
pub mod x86dec;
pub mod vmm;
