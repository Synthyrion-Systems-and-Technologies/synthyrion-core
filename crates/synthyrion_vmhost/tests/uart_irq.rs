// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a U4 evidence (HOST tests): the 16550's interrupt side -- what the Linux 8250 driver needs before a tty write leaves the guest. HOST strength.

use synthyrion_vmhost::bus::PortDevice;
use synthyrion_vmhost::uart::{Plant, Uart16550, COM1};

const IER: u16 = COM1 + 1;
const IIR: u16 = COM1 + 2;
const MCR: u16 = COM1 + 4;

fn scenario(plant: Plant) -> Result<(), String> {
    let mut u = Uart16550::new(COM1).with_plant(plant);
    // OUT2 low: the line is gated, whatever the part wants
    u.port_write(IER, 1, 2);
    if u.take_irq_edge() {
        return Err("an interrupt escaped with OUT2 clear".into());
    }
    u.port_write(MCR, 1, 0x08);
    // enabling the THRE interrupt with an empty holding register: pending, reported by IIR=0x02, cleared by reading it
    u.port_write(IER, 1, 0);
    u.port_write(IER, 1, 2);
    if !u.take_irq_edge() {
        return Err("no THRE interrupt after enabling ETBEI with THR empty".into());
    }
    if u.take_irq_edge() {
        return Err("one assertion reported twice".into());
    }
    if u.port_read(IIR, 1) != 0x02 {
        return Err("IIR does not report THRE".into());
    }
    if u.port_read(IIR, 1) != 0x01 {
        return Err("reading IIR did not clear THRE".into());
    }
    // a transmit re-raises it (transmit is instant), and the byte arrives
    u.port_write(COM1, 1, u32::from(b'A'));
    if !u.take_irq_edge() || u.port_read(IIR, 1) != 0x02 {
        return Err("a THR write did not re-raise THRE".into());
    }
    if u.output() != b"A" {
        return Err("byte lost".into());
    }
    // receive data outranks THRE
    u.port_write(IER, 1, 3);
    u.push_input(b'x');
    if u.port_read(IIR, 1) != 0x04 {
        return Err("received data not reported first".into());
    }
    Ok(())
}

#[test]
fn the_8250_driver_contract_holds() {
    scenario(Plant::None).unwrap();
}

#[test]
fn plant_no_thre_interrupt_is_convicted() {
    assert!(scenario(Plant::NoThreInterrupt).is_err());
}
