// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **UEFI A/B boot slots — the loader's decision** (UEFI-AB-FLAG-1 + DESKTOP-AB-1 "build the UEFI version", owner 2026-10-03;
//! lane KERNEL-FINISH 2026-10-08).
//!
//! The test server boots SYNTHYRION through UEFI, and the owner chose: slots A and B are FILES on the ESP (`\EFI\SYNTHYRION\SLOT_A.EFI`,
//! `\EFI\SYNTHYRION\SLOT_B.EFI`, each with a detached `.SIG`), and the slot/trial/promote flag is ONE SYNTHYRION-owned UEFI variable,
//! written only on a state change, never per boot. This module is the pure half of that loader: what the record looks like
//! on the wire and what the loader decides from it. No firmware calls, no clock — every rule is a host test.
//!
//! The state machine itself is [`crate::update::SlotState`] (the same one the firmware A/B layout uses): a trial slot gets
//! [`crate::update::TRIAL_BOOTS`] boots, each spent BEFORE the image runs, so a hang, a watchdog reset or a power cut that
//! never reaches the health mark still consumes the trial and the device rolls back by itself.
//!
//! What is added here, and why:
//! * **The signature is checked before a slot becomes a trial candidate** (owner's condition). A new image in the
//!   inactive slot starts a trial only if it verifies under the anchors compiled into the loader; an unsigned or
//!   tampered file is recorded as seen-and-refused and never booted.
//! * **A file is offered for trial once.** The record carries, per slot, the 32-byte wire digest of the last file the
//!   loader judged or booted there, so a rolled-back image does not start a new trial on the next boot (no rollback
//!   loop), the same refused file is not re-judged every boot, and after a promotion the OLD image left in the other slot
//!   is not mistaken for a new one.
//! * **Every slot is re-verified on every boot** before it is started, so a slot file altered after its trial began is
//!   refused at boot time too (the loader starts the exact bytes it verified).
//! * **A record that does not parse is not trusted.** It is replaced by a fresh record on the slot that verifies
//!   (A first). That is the power-cut-mid-write case if the firmware's variable store ever tore a write: the box still
//!   boots a signed image, never an unsigned one.

use crate::update::{Slot, SlotState};

/// Serialized record length: magic(4) + active(1) + trial slot(1) + trial boots left(1) + reserved(1) + seen digest A(32) +
/// seen digest B(32) + check(16).
pub const RECORD_LEN: usize = 4 + 4 + 32 + 32 + 16;
const BODY: usize = RECORD_LEN - 16;

/// Record magic and format version.
pub const RECORD_MAGIC: [u8; 4] = *b"AAB1";

/// The UEFI variable that holds the record (UTF-16 on the firmware side), under [`VENDOR_GUID`].
pub const STATE_VAR: &str = "SynthyrionAbState";
/// The VOLATILE variable the loader sets for the started image: which slot it is (b'A' or b'B').
pub const BOOTED_VAR: &str = "SynthyrionAbBooted";
/// SYNTHYRION's own vendor GUID for its two variables: 1f3b7c52-9a4e-4d1e-8a6b-0a1e5ab00b01 (fields as stored in EFI_GUID).
pub const VENDOR_GUID: (u32, u16, u16, [u8; 8]) = (0x1F3B_7C52, 0x9A4E, 0x4D1E, [0x8A, 0x6B, 0x0A, 0x1E, 0x5A, 0xB0, 0x0B, 0x01]);

/// ESP path of a slot file.
pub const fn slot_path(s: Slot) -> &'static str {
    match s {
        Slot::A => "EFI\\SYNTHYRION\\SLOT_A.EFI",
        Slot::B => "EFI\\SYNTHYRION\\SLOT_B.EFI",
    }
}

/// ESP path of a slot's detached signature.
pub const fn sig_path(s: Slot) -> &'static str {
    match s {
        Slot::A => "EFI\\SYNTHYRION\\SLOT_A.SIG",
        Slot::B => "EFI\\SYNTHYRION\\SLOT_B.SIG",
    }
}

/// The persisted loader record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbRecord {
    /// The slot state machine.
    pub state: SlotState,
    /// Per slot (index 0 = A, 1 = B): wire digest of the last file the loader judged (trial begun or refused) or booted
    /// there. All zero = none yet.
    pub seen: [[u8; 32]; 2],
}

fn slot_byte(s: Slot) -> u8 {
    match s {
        Slot::A => b'A',
        Slot::B => b'B',
    }
}

fn byte_slot(b: u8) -> Option<Slot> {
    match b {
        b'A' => Some(Slot::A),
        b'B' => Some(Slot::B),
        _ => None,
    }
}

fn check16(body: &[u8]) -> [u8; 16] {
    let h = synthyrion_crypto::keccak::sha3_512(body);
    let mut c = [0u8; 16];
    c.copy_from_slice(&h[..16]);
    c
}

impl AbRecord {
    /// A fresh record: `active` known good, no trial, nothing seen.
    pub const fn fresh(active: Slot) -> Self {
        AbRecord { state: SlotState::new(active), seen: [[0u8; 32]; 2] }
    }

    /// Serialize (the check field is SHA3-512 of the first 72 bytes, truncated to 16).
    pub fn to_bytes(&self) -> [u8; RECORD_LEN] {
        let mut b = [0u8; RECORD_LEN];
        b[0..4].copy_from_slice(&RECORD_MAGIC);
        b[4] = slot_byte(self.state.active);
        match self.state.trying {
            Some((s, left)) => {
                b[5] = slot_byte(s);
                b[6] = left;
            }
            None => {
                b[5] = b'-';
                b[6] = 0;
            }
        }
        b[8..40].copy_from_slice(&self.seen[0]);
        b[40..72].copy_from_slice(&self.seen[1]);
        let c = check16(&b[..BODY]);
        b[BODY..].copy_from_slice(&c);
        b
    }

    /// Parse; `None` for a wrong length, magic, slot byte or check. A `None` is never trusted (see the module doc).
    pub fn from_bytes(b: &[u8]) -> Option<AbRecord> {
        if b.len() != RECORD_LEN || b[0..4] != RECORD_MAGIC || b[7] != 0 {
            return None;
        }
        if !synthyrion_crypto::ct_eq(&check16(&b[..BODY]), &b[BODY..]) {
            return None;
        }
        let active = byte_slot(b[4])?;
        let trying = match b[5] {
            b'-' if b[6] == 0 => None,
            x => {
                let s = byte_slot(x)?;
                if s == active || b[6] > crate::update::TRIAL_BOOTS {
                    return None; // a trial of the active slot, or more boots than any trial gets, is not a record we wrote
                }
                Some((s, b[6]))
            }
        };
        let mut seen = [[0u8; 32]; 2];
        seen[0].copy_from_slice(&b[8..40]);
        seen[1].copy_from_slice(&b[40..72]);
        Some(AbRecord { state: SlotState { active, trying }, seen })
    }
}

/// What the loader found for one slot this boot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotFile {
    /// The file and its signature were read.
    pub present: bool,
    /// It verified under the loader's anchors ([`crate::verify_detached`] said Accept).
    pub verified: bool,
    /// Its wire digest (meaningful only when `present`).
    pub digest: [u8; 32],
}

impl SlotFile {
    /// A slot with no file.
    pub const ABSENT: SlotFile = SlotFile { present: false, verified: false, digest: [0u8; 32] };
}

/// What happened, for the serial log and the proof harness (one marker each).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct AbEvents {
    /// The stored record was absent or did not parse; a fresh one was made.
    pub fresh_record: bool,
    /// A new, verified image in the inactive slot was put on trial this boot.
    pub trial_begun: bool,
    /// A new image in the inactive slot did NOT verify and was refused (never a trial).
    pub refused_unsigned: bool,
    /// The trial was spent without a health mark: rolled back to the known-good slot.
    pub rolled_back: bool,
    /// The slot the state machine chose did not verify at boot; the other (verified) slot was booted instead.
    pub chosen_failed_verify: bool,
}

/// The loader's decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbDecision {
    /// The slot to start, or `None` = no slot verifies: refuse to boot anything.
    pub boot: Option<Slot>,
    /// The record to persist (write it BEFORE starting the image).
    pub record: AbRecord,
    /// Whether `record` differs from what was stored (write only then: the owner's "only on a state change").
    pub changed: bool,
    /// What happened.
    pub events: AbEvents,
}

fn idx(s: Slot) -> usize {
    match s {
        Slot::A => 0,
        Slot::B => 1,
    }
}

fn file_of(s: Slot, a: &SlotFile, b: &SlotFile) -> SlotFile {
    match s {
        Slot::A => *a,
        Slot::B => *b,
    }
}

/// **THE DECISION.** `stored` is the variable's bytes (`None` = absent/unreadable); `a`/`b` what was read and verified.
pub fn decide(stored: Option<&[u8]>, a: &SlotFile, b: &SlotFile) -> AbDecision {
    let mut ev = AbEvents::default();
    let parsed = stored.and_then(AbRecord::from_bytes);
    let mut rec = match parsed {
        Some(r) => r,
        None => {
            ev.fresh_record = true;
            // Never trust a record we cannot read: start from the slot that verifies, A first.
            let first = if a.verified || !b.verified { Slot::A } else { Slot::B };
            let mut r = AbRecord::fresh(first);
            // Both current files count as seen: a lost record must not turn an old image into a new trial.
            r.seen = [a.digest, b.digest];
            r
        }
    };
    let before = parsed;

    // 0. The known-good slot's file is, by definition, seen there (updates are only ever written to the OTHER slot), so
    //    after a promotion the old image left behind is never mistaken for a new one.
    let act = file_of(rec.state.active, a, b);
    if act.present && rec.state.trying.is_none() {
        rec.seen[idx(rec.state.active)] = act.digest;
    }

    // 1. A NEW file in the inactive slot (no trial pending): judge it once. Signature BEFORE trial.
    if rec.state.trying.is_none() {
        let other = rec.state.active.other();
        let inactive = file_of(other, a, b);
        if inactive.present && inactive.digest != rec.seen[idx(other)] {
            rec.seen[idx(other)] = inactive.digest;
            if inactive.verified {
                rec.state.begin_trial();
                ev.trial_begun = true;
            } else {
                ev.refused_unsigned = true;
            }
        }
    }

    // 2. The state machine's choice (spends one trial boot before the image runs).
    let had_trial = rec.state.trying.is_some();
    let mut choice = rec.state.on_boot();
    if had_trial && rec.state.trying.is_none() {
        ev.rolled_back = true;
    }

    // 3. Re-verify what is about to run. A trial slot that no longer verifies is abandoned; a known-good slot that no
    //    longer verifies hands over to the other slot if (and only if) that one verifies.
    if !file_of(choice, a, b).verified {
        ev.chosen_failed_verify = true;
        if rec.state.trying.map(|(s, _)| s) == Some(choice) {
            rec.state.trying = None;
            ev.rolled_back = true;
            choice = rec.state.active;
        } else {
            let other = choice.other();
            if file_of(other, a, b).verified {
                rec.state = SlotState::new(other);
                choice = other;
            }
        }
    }
    let boot = if file_of(choice, a, b).verified { Some(choice) } else { None };
    if let Some(s) = boot {
        rec.seen[idx(s)] = file_of(s, a, b).digest; // what runs in a slot is, by definition, seen there
    }
    let changed = before != Some(rec);
    AbDecision { boot, record: rec, changed, events: ev }
}

/// The started image passed its health check: the record to write (if any). `booted` is the [`BOOTED_VAR`] byte.
pub fn on_healthy(stored: Option<&[u8]>, booted: u8) -> Option<AbRecord> {
    let mut rec = stored.and_then(AbRecord::from_bytes)?;
    let slot = byte_slot(booted)?;
    let before = rec;
    rec.state.mark_healthy(slot);
    if rec != before {
        Some(rec)
    } else {
        None
    }
}

/// The byte the loader stores in [`BOOTED_VAR`].
pub fn booted_byte(s: Slot) -> u8 {
    slot_byte(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(present: bool, verified: bool, d: u8) -> SlotFile {
        SlotFile { present, verified, digest: [d; 32] }
    }

    #[test]
    fn record_round_trips_and_rejects_damage() {
        let mut r = AbRecord::fresh(Slot::A);
        r.state.begin_trial();
        r.seen = [[7; 32], [8; 32]];
        let b = r.to_bytes();
        assert_eq!(AbRecord::from_bytes(&b), Some(r));
        for i in 0..RECORD_LEN {
            let mut x = b;
            x[i] ^= 0x01;
            assert_eq!(AbRecord::from_bytes(&x), None, "a flipped byte {i} must not parse");
        }
        assert_eq!(AbRecord::from_bytes(&b[..RECORD_LEN - 1]), None);
    }

    #[test]
    fn first_boot_on_a_fresh_device_boots_a_and_writes_once() {
        let d = decide(None, &f(true, true, 1), &SlotFile::ABSENT);
        assert_eq!(d.boot, Some(Slot::A));
        assert!(d.changed && d.events.fresh_record);
        let again = decide(Some(&d.record.to_bytes()), &f(true, true, 1), &SlotFile::ABSENT);
        assert_eq!(again.boot, Some(Slot::A));
        assert!(!again.changed, "a steady boot writes nothing (the owner's 'only on a state change')");
    }

    #[test]
    fn a_signed_update_is_tried_then_promoted_by_health() {
        let base = AbRecord::fresh(Slot::A).to_bytes();
        let d = decide(Some(&base), &f(true, true, 1), &f(true, true, 2));
        assert!(d.events.trial_begun);
        assert_eq!(d.boot, Some(Slot::B));
        let after = on_healthy(Some(&d.record.to_bytes()), b'B').expect("health on the trial slot promotes it");
        assert_eq!(after.state, SlotState::new(Slot::B));
        let next = decide(Some(&after.to_bytes()), &f(true, true, 1), &f(true, true, 2));
        assert_eq!(next.boot, Some(Slot::B));
        assert!(!next.events.trial_begun, "the old image in A is not a new trial");
    }

    #[test]
    fn an_unsigned_update_is_refused_and_never_booted() {
        let base = AbRecord::fresh(Slot::A).to_bytes();
        let d = decide(Some(&base), &f(true, true, 1), &f(true, false, 9));
        assert!(d.events.refused_unsigned && !d.events.trial_begun);
        assert_eq!(d.boot, Some(Slot::A));
        let again = decide(Some(&d.record.to_bytes()), &f(true, true, 1), &f(true, false, 9));
        assert!(!again.changed, "the same refused file is judged once");
    }

    #[test]
    fn a_hung_update_rolls_back_after_its_trial_boots_and_is_not_retried() {
        let mut bytes = AbRecord::fresh(Slot::A).to_bytes().to_vec();
        let (a, b) = (f(true, true, 1), f(true, true, 2));
        let mut boots = alloc::vec::Vec::new();
        for _ in 0..5 {
            let d = decide(Some(&bytes), &a, &b);
            boots.push(d.boot.unwrap());
            bytes = d.record.to_bytes().to_vec(); // never healthy: a hang / watchdog reset every time
        }
        assert_eq!(boots, [Slot::B, Slot::B, Slot::A, Slot::A, Slot::A]);
    }

    #[test]
    fn a_trial_file_altered_after_the_trial_began_is_refused_at_boot() {
        let base = AbRecord::fresh(Slot::A).to_bytes();
        let d = decide(Some(&base), &f(true, true, 1), &f(true, true, 2));
        let tampered = f(true, false, 2);
        let d2 = decide(Some(&d.record.to_bytes()), &f(true, true, 1), &tampered);
        assert_eq!(d2.boot, Some(Slot::A));
        assert!(d2.events.chosen_failed_verify && d2.events.rolled_back);
    }

    #[test]
    fn health_from_the_old_slot_never_promotes_a_trial() {
        let mut r = AbRecord::fresh(Slot::A);
        r.state.begin_trial();
        assert_eq!(on_healthy(Some(&r.to_bytes()), b'A'), None);
        assert_eq!(on_healthy(Some(&r.to_bytes()), b'X'), None);
    }

    #[test]
    fn nothing_verifies_means_nothing_boots() {
        let d = decide(None, &f(true, false, 1), &f(true, false, 2));
        assert_eq!(d.boot, None);
        let d = decide(None, &SlotFile::ABSENT, &SlotFile::ABSENT);
        assert_eq!(d.boot, None);
    }

    #[test]
    fn a_lost_record_does_not_turn_the_old_image_into_a_trial() {
        // After a promotion to B, the record is lost (torn write): A still holds the OLD signed image.
        let d = decide(None, &f(true, true, 1), &f(true, true, 2));
        assert_eq!(d.boot, Some(Slot::A), "A first when both verify");
        assert!(!d.events.trial_begun);
    }

    #[test]
    fn a_broken_known_good_slot_hands_over_to_a_verified_other() {
        let base = AbRecord::fresh(Slot::A).to_bytes();
        // B was already judged (seen), A has since been damaged.
        let mut r = AbRecord::from_bytes(&base).unwrap();
        r.seen = [[1; 32], [2; 32]];
        let d = decide(Some(&r.to_bytes()), &f(true, false, 1), &f(true, true, 2));
        assert_eq!(d.boot, Some(Slot::B));
        assert_eq!(d.record.state, SlotState::new(Slot::B));
    }
}
