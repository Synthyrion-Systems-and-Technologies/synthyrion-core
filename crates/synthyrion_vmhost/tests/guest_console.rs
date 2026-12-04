// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U4 evidence (HOST tests): the shape of the Linux guest's last act -- its init writes a line to the console (the 16550), then the kernel powers off by halting with
//! interrupts DISABLED -- driven through the VMM's exit dispatch with the timer platform live and unmasked. The line must reach the UART output byte for byte, and the HLT must END
//! the run (Verdict::Halted), not be woken by the still-ticking timer. HOST strength; the VM run is `hwrun/vmhost_wsl.py --set linux_scene`.
//! Plant: `Plant::HltIgnoresIf` (a HLT with IF=0 is woken like IF=1) must be convicted by the same assertion.

use synthyrion_vmhost::bus::{PortBus, PortDevice};
use synthyrion_vmhost::pic::PicPair;
use synthyrion_vmhost::pit::Pit;
use synthyrion_vmhost::uart::{Uart16550, COM1, COM1_PORTS};
use synthyrion_vmhost::vmm::{ExitCtx, GuestExit, Plant, Verdict, Vmm};
use hypervisor::runloop::GuestRegs;
use std::sync::{Arc, Mutex};

struct SharedUart(Arc<Mutex<Uart16550>>);
impl PortDevice for SharedUart {
    fn port_read(&mut self, port: u16, size: u8) -> u32 {
        self.0.lock().unwrap().port_read(port, size)
    }
    fn port_write(&mut self, port: u16, size: u8, value: u32) {
        self.0.lock().unwrap().port_write(port, size, value)
    }
}

const LINE: &[u8] = b"SYNT-GUEST-INIT: Linux userspace is up\nLinux (none) 7.0.0-42-generic\n";

fn qual(port: u16, is_in: bool) -> u64 {
    (u64::from(is_in) << 3) | (u64::from(port) << 16)
}

/// Returns (bytes the UART received, the verdict of the final CLI;HLT).
fn scenario(plant: Plant) -> (Vec<u8>, Verdict) {
    let uart = Arc::new(Mutex::new(Uart16550::new(COM1)));
    let mut bus = PortBus::new();
    bus.register(COM1, COM1_PORTS, Box::new(SharedUart(uart.clone()))).unwrap();
    let mut v = Vmm::new(bus, 0x10_0000, 0x10_0000).with_plant(plant);
    v.install_timer(PicPair::new(), Pit::new()).unwrap();
    // program the 8254 channel 0 as a rate generator so a tick IS pending (unmasked IRQ0: the controller's masks start clear)
    for (port, val) in [(0x43u16, 0x34u8), (0x40, 0xA9), (0x40, 0x04)] {
        let mut c = ExitCtx { regs: GuestRegs { rax: u64::from(val), ..GuestRegs::default() }, rip: 0x1000, instr_len: 1, rflags: 1 << 9 };
        assert_eq!(v.handle(GuestExit::Io { qualification: qual(port, false) }, &mut c), Verdict::Resume);
    }
    for &b in LINE {
        // a driver polls the line status, then writes the byte
        let mut c = ExitCtx { regs: GuestRegs::default(), rip: 0x2000, instr_len: 1, rflags: 1 << 9 };
        assert_eq!(v.handle(GuestExit::Io { qualification: qual(COM1 + 5, true) }, &mut c), Verdict::Resume);
        assert_ne!(c.regs.rax & 0x20, 0, "THR must read empty");
        c.regs.rax = u64::from(b);
        assert_eq!(v.handle(GuestExit::Io { qualification: qual(COM1, false) }, &mut c), Verdict::Resume);
    }
    // the kernel's power-off: interrupts off, then HLT
    let mut c = ExitCtx { regs: GuestRegs::default(), rip: 0x3000, instr_len: 1, rflags: 0 };
    let verdict = v.handle(GuestExit::Hlt, &mut c);
    let out = uart.lock().unwrap().output().to_vec();
    (out, verdict)
}

#[test]
fn the_init_line_reaches_the_console_byte_for_byte_and_the_final_halt_ends_the_run() {
    let (out, verdict) = scenario(Plant::None);
    assert_eq!(out, LINE);
    assert_eq!(verdict, Verdict::Halted, "a HLT with IF=0 must end the run even with a live timer");
}

#[test]
fn plant_hlt_ignoring_if_is_convicted() {
    let (_, verdict) = scenario(Plant::HltIgnoresIf);
    assert_ne!(verdict, Verdict::Halted, "the plant must make the same assertion fail");
}
