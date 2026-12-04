// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! B15 logic tests. Each names the plant that turns it RED (`--features plant_*`).
use synthyrion_smp::layout::*;
use synthyrion_smp::lock::TicketLock;
use synthyrion_smp::madt::*;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

/// A well-formed MADT holding the given raw entries.
fn table(entries: &[Vec<u8>]) -> Vec<u8> {
    let mut t = vec![0u8; 44];
    t[0..4].copy_from_slice(b"APIC");
    t[36..40].copy_from_slice(&0xFEE0_0000u32.to_le_bytes());
    for e in entries {
        t.extend_from_slice(e);
    }
    refix(&mut t);
    t
}
fn xapic(uid: u8, id: u8, flags: u32) -> Vec<u8> {
    let mut e = vec![0, 8, uid, id];
    e.extend_from_slice(&flags.to_le_bytes());
    e
}
fn x2apic(id: u32, flags: u32, uid: u32) -> Vec<u8> {
    let mut e = vec![9, 16, 0, 0];
    e.extend_from_slice(&id.to_le_bytes());
    e.extend_from_slice(&flags.to_le_bytes());
    e.extend_from_slice(&uid.to_le_bytes());
    e
}
/// Recompute the length and checksum so a test can corrupt exactly one thing.
fn refix(t: &mut [u8]) {
    t[9] = 0;
    let l = t.len() as u32;
    t[4..8].copy_from_slice(&l.to_le_bytes());
    let s = t.iter().fold(0u8, |a, &b| a.wrapping_add(b));
    t[9] = 0u8.wrapping_sub(s);
}

#[test]
fn four_enabled_cpus_become_three_targets_when_the_bsp_is_zero() {
    let m = parse_madt(&table(&[xapic(0, 0, 1), xapic(1, 1, 1), xapic(2, 2, 1), xapic(3, 3, 1)])).unwrap();
    assert_eq!(m.cpus.len(), 4);
    assert_eq!(m.lapic_base, 0xFEE0_0000);
    assert_eq!(ap_targets(&m, 0), (vec![1, 2, 3], 0));
    // a BSP that is not core 0 is never sent to itself
    assert_eq!(ap_targets(&m, 2).0, vec![0, 1, 3]);
}

#[test]
fn a_cpu_the_firmware_left_disabled_is_not_started() {
    let m = parse_madt(&table(&[xapic(0, 0, 1), xapic(1, 1, 0), xapic(2, 2, 2), xapic(3, 3, 1)])).unwrap();
    assert_eq!(ap_targets(&m, 0).0, vec![3], "disabled (0) and merely online-capable (2) are not started");
}

#[test]
fn a_bsp_in_x2apic_mode_sends_to_every_id_including_those_above_the_xapic_range() {
    let m = parse_madt(&table(&[xapic(0, 0, 1), x2apic(0x100, 1, 9), x2apic(5, 1, 5), x2apic(5, 1, 5), x2apic(0x40, 0, 6), x2apic(0xFFFF_FFFF, 1, 7)])).unwrap();
    assert_eq!(ap_targets_x2apic(&m, 0), vec![0x100, 5], "id 0x100 is addressed, 5 once, a disabled one and the reserved broadcast id never");
    assert_eq!(ap_targets_x2apic(&m, 5), vec![0, 0x100], "the BSP is never its own target");
}

#[test]
fn x2apic_ids_above_the_xapic_range_are_counted_as_skipped_not_sent() {
    let m = parse_madt(&table(&[xapic(0, 0, 1), x2apic(0x100, 1, 9), x2apic(5, 1, 5), x2apic(5, 1, 5)])).unwrap();
    let (t, skipped) = ap_targets(&m, 0);
    assert_eq!(t, vec![5], "id 5 once (duplicate entry dropped)");
    assert_eq!(skipped, 1);
}

#[test]
fn the_lapic_address_override_wins() {
    let mut e = vec![5, 12, 0, 0];
    e.extend_from_slice(&0xFEE1_0000u64.to_le_bytes());
    let m = parse_madt(&table(&[e, xapic(0, 0, 1)])).unwrap();
    assert_eq!(m.lapic_base, 0xFEE1_0000);
}

#[test]
fn hostile_tables_are_refused_not_looped_on_or_read_past() {
    // an entry whose length byte is 0 or 1 would loop forever
    for bad in [0u8, 1] {
        let t = table(&[vec![0, bad, 0, 0, 0, 0, 0, 0]]);
        assert_eq!(parse_madt(&t), Err(MadtError::EntryTooShort), "length {bad}");
    }
    // an entry that claims to extend past the table
    let t = table(&[vec![0, 200, 0, 0, 1, 0, 0, 0]]);
    assert_eq!(parse_madt(&t), Err(MadtError::EntryOutsideTable));
    // length field larger than the buffer
    let mut t = table(&[xapic(0, 0, 1)]);
    t[4..8].copy_from_slice(&9999u32.to_le_bytes());
    assert_eq!(parse_madt(&t), Err(MadtError::LengthOutsideBuffer));
    // wrong signature, bad checksum, too short, a lone trailing byte
    let mut t = table(&[xapic(0, 0, 1)]);
    t[0] = b'X';
    assert_eq!(parse_madt(&t), Err(MadtError::BadSignature));
    let mut t = table(&[xapic(0, 0, 1)]);
    t[9] = t[9].wrapping_add(1);
    assert_eq!(parse_madt(&t), Err(MadtError::BadChecksum));
    assert_eq!(parse_madt(&[0u8; 10]), Err(MadtError::TooShort));
    let mut t = table(&[xapic(0, 0, 1)]);
    t.push(0);
    refix(&mut t);
    assert_eq!(parse_madt(&t), Err(MadtError::EntryOutsideTable));
}

#[test]
fn a_huge_cpu_list_is_capped_and_says_so() {
    let es: Vec<Vec<u8>> = (0..700u32).map(|i| x2apic(i, 1, i)).collect();
    let m = parse_madt(&table(&es)).unwrap();
    assert_eq!(m.cpus.len(), MAX_ENTRIES);
    assert!(m.truncated);
}

#[test]
fn sipi_vector_is_the_page_number_and_only_for_a_low_aligned_page() {
    assert_eq!(sipi_vector(0x8000), Some(8));
    assert_eq!(sipi_vector(0x9F000), Some(0x9F));
    assert_eq!(sipi_vector(0x8800), None, "not page aligned");
    assert_eq!(sipi_vector(0x10_0000), None, "above 1 MiB cannot be expressed");
    assert_eq!(sipi_vector(0), None);
    assert!(slots_inside_page());
}

#[test]
fn per_core_stacks_never_share_a_byte_and_stay_in_the_area() {
    let area = 0x1000_0000u64;
    let n = 7;
    for a in 1..=n {
        let top = stack_top(area, n, a).unwrap();
        assert!(top <= area + (n * STACK_BYTES) as u64 && top - STACK_BYTES as u64 >= area, "ap {a} inside the area");
        for b in 1..=n {
            assert!(!stacks_overlap(area, n, a, b), "{a} vs {b}");
        }
    }
    assert_eq!(stack_top(area, n, 0), None, "the BSP keeps its own stack");
    assert_eq!(stack_top(area, n, n + 1), None, "no stack beyond the area");
    assert_eq!(stack_top(u64::MAX - 10, n, 1), None, "an area that wraps is refused");
}

/// The lock excludes: many threads, each inside the critical section bumps a witness that must read 0 on entry. Under a lock that admits everyone
/// (plant_lock_noop) the witness is seen non-zero.
#[test]
fn the_ticket_lock_admits_one_at_a_time() {
    let lock = Arc::new(TicketLock::new());
    let inside = Arc::new(AtomicU32::new(0));
    let violations = Arc::new(AtomicU32::new(0));
    let hs: Vec<_> = (0..4)
        .map(|_| {
            let (l, i, v) = (lock.clone(), inside.clone(), violations.clone());
            std::thread::spawn(move || {
                for _ in 0..3000 {
                    l.lock();
                    if i.fetch_add(1, Ordering::SeqCst) != 0 {
                        v.fetch_add(1, Ordering::SeqCst);
                    }
                    std::thread::yield_now();
                    i.fetch_sub(1, Ordering::SeqCst);
                    l.unlock();
                }
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
    assert_eq!(violations.load(Ordering::SeqCst), 0, "two threads were inside at once");
    assert!(!lock.is_held());
    assert_eq!(lock.tickets_issued(), 4 * 3000);
}

#[test]
fn the_lock_serves_in_arrival_order_and_try_lock_does_not_barge() {
    let l = TicketLock::new();
    assert_eq!(l.lock(), 0);
    assert_eq!(l.try_lock(), None, "held: try_lock fails");
    l.unlock();
    assert_eq!(l.try_lock(), Some(1));
    assert_eq!(l.try_lock(), None);
    l.unlock();
    assert!(!l.is_held());
}
/// The flush plan follows CPUID exactly (SDM / AMD APM bits), and says by NAME what a CPU lacks. PLANT `plant_timeprot_ignore_cpuid` claims everything and this goes RED.
#[test]
fn the_time_protection_flush_plan_follows_cpuid_and_names_what_is_missing() {
    use synthyrion_smp::timeprot::*;
    // a CPU with none of them (QEMU qemu64): nothing supported, all three named
    let none = plan_from_cpuid(0xD, 0, 0x8000_0008, 0);
    assert_eq!(none, FlushPlan { l1d_flush: false, ibpb: false, md_clear: false, l1d_sweep: true, l2_sweep: false, tlb_flush: false, llc_wbinvd: false }, "the software L1D sweep stands in for the missing MSR");
    assert_eq!(none.missing().iter().flatten().count(), 3);
    assert_eq!(none.supported_count(), 0);
    // Intel: all three
    let all = plan_from_cpuid(0x16, (1 << 28) | (1 << 26) | (1 << 10), 0x8000_0008, 0);
    assert_eq!((all.l1d_flush, all.ibpb, all.md_clear), (true, true, true));
    assert!(all.missing().iter().all(|m| m.is_none()));
    // MD_CLEAR only
    let md = plan_from_cpuid(7, 1 << 10, 0, 0);
    assert_eq!((md.l1d_flush, md.ibpb, md.md_clear), (false, false, true));
    assert!(md.missing()[2].is_none() && md.missing()[0].unwrap().contains("L1D") && md.missing()[1].unwrap().contains("IBPB"));
    // AMD: IBPB from the extended leaf, nothing from leaf 7
    let amd = plan_from_cpuid(0xD, 0, 0x8000_0021, 1 << 12);
    assert_eq!((amd.l1d_flush, amd.ibpb, amd.md_clear), (false, true, false));
    // leaf 7 not present: its bits are ignored even if set
    let old = plan_from_cpuid(6, u32::MAX, 0, 0);
    assert_eq!(old.supported_count(), 0, "a CPU whose max leaf is below 7 has no leaf-7 features, whatever the register holds");
    // the AMD bit is ignored when the extended leaf does not exist
    assert!(!plan_from_cpuid(0xD, 0, 0x8000_0001, 1 << 12).ibpb);
}

/// Cores whose x2APIC ids share their low 8 bits (0x001 and 0x101) are DIFFERENT cores: the dense lookup tells them apart. PLANT `plant_smp_lowbits_index` (the old 256-entry-table behaviour)
/// makes both resolve to the same slot and this goes RED.
#[test]
fn two_cores_whose_apic_ids_share_their_low_eight_bits_get_different_core_indexes() {
    use synthyrion_smp::coreidx::{core_index, ids_are_distinct};
    let ids = [0u32, 1, 0x101, 0x102, 0x1_0001];
    assert!(ids_are_distinct(&ids));
    for (i, &id) in ids.iter().enumerate() {
        assert_eq!(core_index(&ids, id), Some(i), "id {id:#x} must be core {i}");
    }
    assert_eq!(core_index(&ids, 0x201), None, "an id no core reported is nobody");
    assert!(!ids_are_distinct(&[0, 5, 5]));
}

/// The machine-check decoder reads the architectural bits (SDM Vol.3 15.3.1 / 15.3.2) and calls only restartable, context-intact errors survivable.
#[test]
fn the_machine_check_status_registers_decode_to_the_architectural_fields() {
    use synthyrion_smp::mce::*;
    let g = decode_mcg(0b101);
    assert!(g.ripv && !g.eipv && g.mcip);
    // VAL | UC | EN | ADDRV, MCA code 0x0150, model code 0x0A
    let s = (1u64 << 63) | (1 << 61) | (1 << 60) | (1 << 58) | (0x0A << 16) | 0x0150;
    let b = decode_bank(s);
    assert!(b.valid && b.uncorrected && b.enabled && b.addr_valid && !b.pcc && !b.overflow && !b.misc_valid);
    assert_eq!((b.mca_code, b.model_code), (0x0150, 0x0A));
    assert!(survivable(g, b), "uncorrected but context intact and restartable");
    assert!(!survivable(decode_mcg(0b100), b), "RIPV clear: the program cannot be restarted");
    assert!(!survivable(g, decode_bank(s | (1 << 57))), "PCC set: the processor context is corrupt");
    assert!(survivable(decode_mcg(0), decode_bank((1u64 << 63) | 0x0010)), "a corrected error is survivable");
    assert!(!survivable(g, decode_bank(0)), "an invalid bank reports nothing");
}
