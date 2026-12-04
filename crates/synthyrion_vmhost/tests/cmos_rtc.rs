// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F27a (smp_virtual_tsc, 2026-11-16, HOST tests): the CMOS real-time clock at ports 0x70/0x71.
//! The failure it closes: with no device on those ports the bus reads all ones, register 0x0A reads UIP ("update in progress") set forever, and a Linux guest waits out its whole
//! one-second timeout on each of three RTC accesses at boot; on the trapped virtual TSC that is about 750,000 exits per access.
//! Plant `CmosPlant::UipStuck` (what the unclaimed bus gave): the status-register tests below turn RED.

use synthyrion_vmhost::bus::{PortBus, PortDevice};
use synthyrion_vmhost::cmos::{Cmos, CmosPlant, CMOS_DATA, CMOS_INDEX, CMOS_PORTS, FIXED_DAY, FIXED_MONTH, FIXED_YEAR, UIP};

fn read_reg(c: &mut Cmos, reg: u8) -> u8 {
    c.port_write(CMOS_INDEX, 1, u32::from(reg));
    c.port_read(CMOS_DATA, 1) as u8
}

fn status_never_uip(plant: CmosPlant) -> Result<(), String> {
    let mut c = Cmos::new().with_plant(plant);
    for n in 0..10_000u32 {
        let a = read_reg(&mut c, 0x0A);
        if a & UIP != 0 {
            return Err(format!("read {n} of register 0x0A shows update-in-progress (0x{a:02X})"));
        }
    }
    Ok(())
}

#[test]
fn register_a_never_reports_update_in_progress() {
    status_never_uip(CmosPlant::None).unwrap();
}

#[test]
fn the_stuck_uip_plant_is_convicted() {
    let e = status_never_uip(CmosPlant::UipStuck).unwrap_err();
    assert!(e.contains("update-in-progress"), "{e}");
}

#[test]
fn the_time_reads_back_as_the_one_fixed_instant() {
    let mut c = Cmos::new();
    assert_eq!(read_reg(&mut c, 0x00), 0, "seconds");
    assert_eq!(read_reg(&mut c, 0x02), 0, "minutes");
    assert_eq!(read_reg(&mut c, 0x04), 0, "hours");
    assert_eq!(read_reg(&mut c, 0x07), FIXED_DAY, "day");
    assert_eq!(read_reg(&mut c, 0x08), FIXED_MONTH, "month");
    assert_eq!(read_reg(&mut c, 0x09), FIXED_YEAR, "year");
    assert_eq!(read_reg(&mut c, 0x32), 20, "century");
    // binary data and 24-hour mode, so the guest needs no BCD decoding
    assert_eq!(read_reg(&mut c, 0x0B) & 0x06, 0x06);
    // the battery is good
    assert_eq!(read_reg(&mut c, 0x0D) & 0x80, 0x80);
}

#[test]
fn the_clock_is_frozen_and_follows_no_host_clock() {
    let mut c = Cmos::new();
    let first: Vec<u8> = (0..10u8).map(|r| read_reg(&mut c, r)).collect();
    for _ in 0..1000 {
        let again: Vec<u8> = (0..10u8).map(|r| read_reg(&mut c, r)).collect();
        assert_eq!(again, first, "the time registers changed between reads");
    }
}

#[test]
fn the_index_write_latches_and_ignores_the_nmi_mask_bit() {
    let mut c = Cmos::new();
    // 0x8A = register 0x0A with the NMI-disable bit set: the index is 0x0A
    c.port_write(CMOS_INDEX, 1, 0x8A);
    let a = c.port_read(CMOS_DATA, 1) as u8;
    assert_eq!(a, 0x26, "register A through an NMI-masked index");
    // a register the guest writes reads back (the guest keeps scratch bytes in CMOS RAM)
    c.port_write(CMOS_INDEX, 1, 0x40);
    c.port_write(CMOS_DATA, 1, 0x5A);
    assert_eq!(read_reg(&mut c, 0x40), 0x5A);
    // UIP, the interrupt flags and the battery bit cannot be written
    c.port_write(CMOS_INDEX, 1, 0x0A);
    c.port_write(CMOS_DATA, 1, 0xFF);
    assert_eq!(read_reg(&mut c, 0x0A) & UIP, 0, "a guest write must not set UIP");
    c.port_write(CMOS_INDEX, 1, 0x0D);
    c.port_write(CMOS_DATA, 1, 0x00);
    assert_eq!(read_reg(&mut c, 0x0D), 0x80, "the battery bit is read-only");
}

#[test]
fn on_the_bus_the_ports_are_claimed_and_register_a_is_not_all_ones() {
    // the baseline: nothing on the ports, so the bus answers all ones, UIP set, and the read is counted as unclaimed
    let mut bare = PortBus::new();
    bare.write(CMOS_INDEX, 1, 0x0A);
    let a = bare.read(CMOS_DATA, 1);
    assert_eq!(a & u32::from(UIP), u32::from(UIP), "the bare bus reads all ones (UIP set)");
    assert_eq!(bare.unclaimed_reads, 1);
    // with the clock claimed, the same access reaches the device and nothing is unclaimed
    let mut bus = PortBus::new();
    bus.register(CMOS_INDEX, CMOS_PORTS, Box::new(Cmos::new())).unwrap();
    bus.write(CMOS_INDEX, 1, 0x0A);
    let a = bus.read(CMOS_DATA, 1);
    assert_eq!(a & u32::from(UIP), 0);
    assert_eq!(bus.unclaimed_reads, 0);
    assert_eq!(bus.unclaimed_writes, 0);
}
