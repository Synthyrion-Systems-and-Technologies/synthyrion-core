// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! F25c maintenance sequences: the instruction text the boot image emits for its TLB and branch-predictor maintenance obeys the Arm ARM's required order (rules R1..R5 in `maint.rs`).
//! This is ordering only: the effect on a real core is untested (no silicon; QEMU TCG has no TLB tags, predictor or caches to leave stale).
#![forbid(unsafe_code)]
use synthyrion_a32::maint::*;

fn lines(s: &str) -> Vec<&str> {
    s.split('\n').collect()
}

fn join(v: &[&str]) -> String {
    v.join("\n")
}

#[test]
fn the_three_sequences_the_image_emits_obey_the_required_order() {
    for (name, seq) in [("tlbi_all", TLBI_ALL), ("tlbi_asid_is", TLBI_ASID_IS), ("set_root", SET_ROOT)] {
        assert_eq!(check_sequence(seq), Ok(()), "{name}: {seq:?}");
    }
}

#[test]
fn each_sequence_really_contains_the_operation_it_is_named_for() {
    // a checker that judged nothing would pass anything: pin what each sequence contains
    let ops = |s: &str| lines(s).iter().map(|l| classify(l)).collect::<Vec<_>>();
    assert!(ops(TLBI_ALL).contains(&Op::Tlbi) && ops(TLBI_ASID_IS).contains(&Op::Tlbi));
    assert!(ops(SET_ROOT).contains(&Op::Ttbr0Write) && ops(SET_ROOT).contains(&Op::Bpiall));
    assert!(TLBI_ALL.contains("c8, c7, 0"), "TLBIALL");
    assert!(TLBI_ASID_IS.contains("c8, c3, 2"), "TLBIASIDIS");
    assert!(SET_ROOT.contains("c7, c5, 6"), "BPIALL");
}

#[test]
fn classify_reads_the_coprocessor_fields() {
    assert_eq!(classify("mcr p15, 0, r0, c8, c7, 0"), Op::Tlbi);
    assert_eq!(classify("mcr p15, 0, {a}, c8, c3, 2"), Op::Tlbi);
    assert_eq!(classify("mcr p15, 0, {t}, c7, c5, 6"), Op::Bpiall);
    assert_eq!(classify("mcr p15, 0, {t}, c7, c5, 0"), Op::Other, "ICIALLU is not BPIALL");
    assert_eq!(classify("mcrr p15, 0, {lo}, {hi}, c2"), Op::Ttbr0Write);
    assert_eq!(classify("mcrr p15, 0, {lo}, {hi}, c14"), Op::Other);
    assert_eq!((classify("dsb ish"), classify("dsb ishst"), classify("isb")), (Op::Dsb, Op::Dsb, Op::Isb));
}

/// PLANT: drop the DSB that sits right before an ISB. The ordering check must convict each sequence by the rule it breaks.
#[test]
fn dropping_the_dsb_before_the_isb_is_convicted() {
    for (name, seq, rule) in [("tlbi_all", TLBI_ALL, "R2"), ("tlbi_asid_is", TLBI_ASID_IS, "R2"), ("set_root", SET_ROOT, "R3")] {
        let l = lines(seq);
        let k = l.iter().rposition(|x| x.starts_with("dsb")).expect("a dsb before the closing isb");
        let mut cut = l.clone();
        cut.remove(k);
        let r = check_sequence(&join(&cut));
        assert!(matches!(r, Err(m) if m.starts_with(rule)), "{name}: dropping the DSB must break {rule}, got {r:?}");
    }
}

#[test]
fn the_other_orderings_are_convicted_too() {
    // no DSB BEFORE the invalidate (R1)
    assert!(matches!(check_sequence("mcr p15, 0, {a}, c8, c3, 2\ndsb ish\nisb"), Err(m) if m.starts_with("R1")));
    // the ISB comes before the DSB (R2)
    assert!(matches!(check_sequence("dsb ishst\nmcr p15, 0, {a}, c8, c3, 2\nisb\ndsb ish"), Err(m) if m.starts_with("R2")));
    // TTBR0 written and no ISB straight after (R4)
    assert!(matches!(check_sequence("mcrr p15, 0, {lo}, {hi}, c2\nmov {t}, #0\nisb"), Err(m) if m.starts_with("R4")));
    // the sequence does not end with an ISB (R5)
    assert!(matches!(check_sequence("dsb ishst\nmcr p15, 0, {a}, c8, c3, 2\ndsb ish\nisb\nmov r0, r0"), Err(m) if m.starts_with("R5")));
    // nothing to judge
    assert!(check_sequence("dsb ish\nisb").is_err());
    assert!(check_sequence("").is_err());
}
