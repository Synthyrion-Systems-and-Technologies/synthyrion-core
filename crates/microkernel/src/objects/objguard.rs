// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SELF-HEAL for the object headers and the scheduling contexts (L5-PREFREEZE-1, T2.11): `objs` and `scs` are `GMap`s (`guardmap.rs`), drop-in replacements for the
//! `BTreeMap`s they replaced. Every header has a working copy (`Obj`, what the code uses) and a guarded copy that must agree, the child list's content included; a read that
//! finds them disagreeing FAILS CLOSED (the object reads as absent). Repair and containment are in `objheal.rs`.
use super::{Payload, Sc};
use crate::framemap::{FrameRec, SLOT_WORDS};
use crate::guardmap::Rec;
use super::SC_REFILL_WORDS;

/// The `domain` of an object header's check words ("OBJH").
pub(crate) const DOM_OBJ: u64 = 0x4F42_4A48;
/// The `domain` of a scheduling context's check words ("SCTX").
pub(crate) const DOM_SC: u64 = 0x5343_5458;

/// The object headers: scalar words parent, flags, payload tag, payload value, first, frames, pad, mark.
// The scheduling contexts are `scstore::ScStore` (U1, unit 5): the whole record, its checks and its place in the index are in the context's own frame. Only the CODEC lives here.

pub(super) fn payload_words(p: &Payload) -> (u64, u64) {
    match *p {
        Payload::None => (0, 0),
        Payload::Task(t) => (1, t),
        Payload::Notification(n) => (2, n),
        Payload::BigFrame(sz) => (3, sz.bytes()),
        Payload::AsidPool => (4, 0),
        Payload::SchedContext(s) => (5, s),
        Payload::Endpoint(e) => (6, e),
        Payload::SignalSlot(s) => (7, s),
        Payload::Ring => (8, 0),
        Payload::Vcpu(v) => (9, v),
        Payload::AsidControl => (10, 0),
        Payload::IoSpace(s) => (11, s),
        Payload::Ept(e) => (12, e),
        Payload::EptTable(t) => (13, t),
    }
}

pub(super) fn payload_of(tag: u64, v: u64) -> Option<Payload> {
    Some(match tag {
        0 => Payload::None,
        1 => Payload::Task(v),
        2 => Payload::Notification(v),
        3 => {
            // the three page sizes in bytes are compile-time constants (`PageSize::bytes` is a const fn): the decode of a header compares, it calls nothing
            const M2_BYTES: u64 = synthyrion_vmm::bigpage::PageSize::M2.bytes();
            const G1_BYTES: u64 = synthyrion_vmm::bigpage::PageSize::G1.bytes();
            const K4_BYTES: u64 = synthyrion_vmm::bigpage::PageSize::K4.bytes();
            if v == M2_BYTES {
                Payload::BigFrame(synthyrion_vmm::bigpage::PageSize::M2)
            } else if v == G1_BYTES {
                Payload::BigFrame(synthyrion_vmm::bigpage::PageSize::G1)
            } else if v == K4_BYTES {
                Payload::BigFrame(synthyrion_vmm::bigpage::PageSize::K4)
            } else {
                return None;
            }
        }
        4 => Payload::AsidPool,
        5 => Payload::SchedContext(v),
        6 => Payload::Endpoint(v),
        7 => Payload::SignalSlot(v),
        8 => Payload::Ring,
        9 => Payload::Vcpu(v),
        10 => Payload::AsidControl,
        11 => Payload::IoSpace(v),
        12 => Payload::Ept(v),
        13 => Payload::EptTable(v),
        _ => return None,
    })
}

/// `Some(x)` as the word `x + 1`, `None` as 0 (the guarded encoding of an optional id): a `match`, no closure.
fn opt_word(o: Option<u64>) -> u64 {
    match o {
        Some(x) => x.wrapping_add(1),
        None => 0,
    }
}

/// The inverse of [`opt_word`]: 0 is `None`, any other word `w` is `Some(w - 1)`.
fn word_opt(w: u64) -> Option<u64> {
    if w == 0 {
        None
    } else {
        Some(w.wrapping_sub(1))
    }
}

impl Sc {
    /// The eight scalar words of a context record, under distinct names (`Rec::scalars` delegates here) so the bound analysis, which keys functions by their readable name, does not confuse
    /// this body with the object header\'s `scalars`.
        // word 6: the NOTIFICATION the context is bound to (F10 MCS 4/n; `Kernel::sc_lend_notification` finds it by `members_where`). word 4: the holder; word 5: the OWNER (F10 MCS 2/n: where a donated context returns to is guarded like the rest, and `Kernel::sc_settle_retiring` finds a task's contexts by it).
        // Words 2 and 3 held the aligned window's `remaining` and `window` until F10 MCS 3/n; the budget accounting is now the refill queue, which is the record's guarded CHILD LIST.
    pub(super) fn scalar_words(&self) -> [u64; 8] {
        [self.budget, self.period, self.consumed, opt_word(self.core), opt_word(self.task), opt_word(self.owner), opt_word(self.notif), 0]
    }

    /// Restore the scalar fields from eight words ([`Sc::scalar_words`]\'s inverse; every word is a legal value of its field).
    fn set_scalar_words(&mut self, w: &[u64; 8]) {
        self.budget = w[0];
        self.period = w[1];
        self.consumed = w[2];
        self.core = word_opt(w[3]);
        self.task = word_opt(w[4]);
        self.owner = word_opt(w[5]);
        self.notif = word_opt(w[6]);
    }
}

impl Rec for Sc {
    const DOMAIN: u64 = DOM_SC;
    const PARENT_WORD: usize = usize::MAX;

    fn scalars(&self) -> [u64; 8] {
        self.scalar_words()
    }

    fn set_scalars(&mut self, w: &[u64; 8]) -> bool {
        self.set_scalar_words(w);
        true
    }

    fn children(&self) -> &[u64] {
        self.refill_words()
    }

    fn set_children(&mut self, c: &[u64]) -> bool {
        self.set_refill_words(c)
    }
}

/// Slot words of a scheduling context: the eight scalar words, the sixteen refill words, the refill count.
const SC_W_REFILLS: usize = 8;
const SC_W_COUNT: usize = SC_W_REFILLS + SC_REFILL_WORDS;
/// The first slot word after the count (it and everything after must be zero).
pub(super) const SC_W_AFTER: usize = SC_W_COUNT + 1;
const _: () = assert!(SC_W_COUNT < SLOT_WORDS, "a scheduling context fits one slot");

/// Word `i` of a slot (0 for an index past it): the one place that reads a slot word, so no codec loop indexes.
fn slot_at(w: &[u64; SLOT_WORDS], i: usize) -> u64 {
    w.get(i).copied().unwrap_or(0)
}

impl FrameRec for Sc {
    #[cfg(test)]
    const CHILD_WORDS: usize = SC_REFILL_WORDS;

    /// The slot words: the eight scalar words, then the sixteen refill words, then the refill count. COUNTED loops with checked access (F29: the bound analysis reads fixed `for` ranges,
    /// not iterator chains); the layout is `SC_W_REFILLS` / `SC_W_COUNT` above.
    fn to_words(&self) -> [u64; SLOT_WORDS] {
        let mut w = [0u64; SLOT_WORDS];
        let s = self.scalar_words();
        for i in 0..SC_W_REFILLS {
            if let (Some(dst), Some(src)) = (w.get_mut(i), s.get(i)) {
                *dst = *src;
            }
        }
        for i in 0..SC_REFILL_WORDS {
            if let (Some(dst), Some(src)) = (w.get_mut(SC_W_REFILLS.saturating_add(i)), self.refills.get(i)) {
                *dst = *src;
            }
        }
        if let Some(c) = w.get_mut(SC_W_COUNT) {
            *c = u64::from(self.nrefill);
        }
        w
    }

    /// The record the slot words describe, and whether they are LEGAL (a count past the array, a refill word past the count, scalar word 7 or any word after the count that is not zero: not
    /// legal; the value is still clamped and usable for repair). COUNTED loops with checked access; behaviour identical to the iterator form it replaced (a differential test pins that).
    fn from_words(w: &[u64; SLOT_WORDS]) -> (Self, bool) {
        let mut sc = Sc::full(0, 0, 0);
        let mut s = [0u64; 8];
        for i in 0..SC_W_REFILLS {
            if let Some(d) = s.get_mut(i) {
                *d = slot_at(w, i);
            }
        }
        sc.set_scalar_words(&s);
        // the count word as a usize (a word that does not fit is "past the array"), and the used words clamped to the array: `match` and compare, no combinator to cost
        let n = match usize::try_from(slot_at(w, SC_W_COUNT)) {
            Ok(n) => n,
            Err(_) => usize::MAX,
        };
        let used = if n > SC_REFILL_WORDS { SC_REFILL_WORDS } else { n };
        let mut legal = n <= SC_REFILL_WORDS && slot_at(w, 7) == 0;
        let mut list = [0u64; SC_REFILL_WORDS];
        for i in 0..SC_REFILL_WORDS {
            let v = slot_at(w, SC_W_REFILLS.saturating_add(i));
            if i < used {
                if let Some(d) = list.get_mut(i) {
                    *d = v;
                }
            } else if v != 0 {
                legal = false;
            }
        }
        for i in SC_W_AFTER..SLOT_WORDS {
            if slot_at(w, i) != 0 {
                legal = false;
            }
        }
        let used_words: &[u64] = match list.get(..used) {
            Some(l) => l,
            None => &[],
        };
        let _ = sc.set_refill_words(used_words);
        (sc, legal)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Sc, SC_REFILL_WORDS};
    use crate::guardmap::Rec;

    use super::super::SC_REFILL_WORDS as RW;
    use super::{SC_W_AFTER, SC_W_COUNT, SC_W_REFILLS};
    use crate::framemap::{FrameRec, SLOT_WORDS};

    /// The codec as it was before F29 (iterator chains), kept here as the REFERENCE the counted-loop codec must equal byte for byte.
    fn old_to_words(sc: &Sc) -> [u64; SLOT_WORDS] {
        let mut w = [0u64; SLOT_WORDS];
        for (dst, src) in w.iter_mut().zip(sc.scalars().iter().chain(sc.refills.iter())) {
            *dst = *src;
        }
        if let Some(c) = w.get_mut(SC_W_COUNT) {
            *c = u64::from(sc.nrefill);
        }
        w
    }

    fn old_from_words(w: &[u64; SLOT_WORDS]) -> (Sc, bool) {
        let at = |i: usize| w.get(i).copied().unwrap_or(0);
        let mut sc = Sc::full(0, 0, 0);
        let _ = sc.set_scalars(&core::array::from_fn(at));
        let n = usize::try_from(at(SC_W_COUNT)).unwrap_or(usize::MAX);
        let used = n.min(RW);
        let list: [u64; RW] = core::array::from_fn(|i| if i < used { at(SC_W_REFILLS.saturating_add(i)) } else { 0 });
        let legal = n <= RW && at(7) == 0 && (used..RW).all(|i| at(SC_W_REFILLS.saturating_add(i)) == 0) && w.iter().skip(SC_W_AFTER).all(|x| *x == 0);
        let _ = sc.set_refill_words(list.get(..used).unwrap_or(&[]));
        (sc, legal)
    }

    fn same(a: &Sc, b: &Sc) -> bool {
        a.scalars() == b.scalars() && a.children() == b.children() && a.refills == b.refills && a.nrefill == b.nrefill
    }

    /// **The slot codec is exactly the old one, and a record survives a round trip.** Enumerated: every refill count 0..=16 with each of the 16 refill positions set to each of four
    /// values, every combination of None / Some for the optional fields at their extremes, slots that are NOT legal (a count past the array, a stray word anywhere in the tail, scalar
    /// word 7, a refill word past the count); then 200,000 random slots. For each: the counted-loop `to_words` / `from_words` equal the old ones, and a legal record round-trips.
    /// Planted fault: the codec drops the last word (`to_words` skips refill word 15) -> this goes RED.
    #[test]
    fn the_slot_codec_equals_the_old_one_and_round_trips_every_enumerated_record() {
        let mut n_checked = 0u64;
        for count in 0..=RW {
            for pos in 0..RW {
                for v in [0u64, 1, u64::MAX, 0xDEAD_BEEF_0000_0001] {
                    let mut sc = Sc::full(5, 10, 3);
                    sc.core = Some(2);
                    sc.task = Some(9);
                    sc.owner = Some(4);
                    sc.notif = Some(7);
                    let mut list = [0u64; RW];
                    list[pos] = v;
                    assert!(sc.set_refill_words(&list[..count]));
                    let w = sc.to_words();
                    assert_eq!(w, old_to_words(&sc), "to_words, count {count} pos {pos} v {v:#x}");
                    let (back, legal) = Sc::from_words(&w);
                    let (oback, olegal) = old_from_words(&w);
                    assert!(same(&back, &oback) && legal == olegal, "from_words, count {count}");
                    assert!(legal && same(&back, &sc), "a record round-trips (count {count} pos {pos})");
                    n_checked += 1;
                }
            }
        }
        // a FULL array: all sixteen refill words distinct and non-zero, including the last
        let mut sc = Sc::full(1, 2, 3);
        let full: Vec<u64> = (1..=RW as u64).map(|i| i.wrapping_mul(0x0101_0101_0101_0101)).collect();
        assert!(sc.set_refill_words(&full));
        let w = sc.to_words();
        assert_eq!(&w[SC_W_REFILLS..SC_W_COUNT], &full[..], "every refill word is in the slot, the last included");
        let (back, legal) = Sc::from_words(&w);
        assert!(legal && same(&back, &sc));
        for core in [None, Some(0u64), Some(u64::MAX - 1)] {
            for task in [None, Some(0u64), Some(u64::MAX - 1)] {
                for owner in [None, Some(1u64)] {
                    for notif in [None, Some(0u64), Some(u64::MAX - 1)] {
                        for budget in [0u64, 1, u64::MAX] {
                            let mut sc = Sc::full(budget, budget.max(1), 0);
                            sc.consumed = budget ^ 0x55;
                            (sc.core, sc.task, sc.owner, sc.notif) = (core, task, owner, notif);
                            let w = sc.to_words();
                            assert_eq!(w, old_to_words(&sc));
                            let (back, legal) = Sc::from_words(&w);
                            assert!(legal && same(&back, &sc));
                            n_checked += 1;
                        }
                    }
                }
            }
        }
        // slots that are NOT legal records
        for count in [RW as u64 + 1, 40, u64::MAX] {
            let mut w = [0u64; SLOT_WORDS];
            w[SC_W_COUNT] = count;
            let ((a, la), (b, lb)) = (Sc::from_words(&w), old_from_words(&w));
            assert!(same(&a, &b) && la == lb && !la, "count {count}");
        }
        for stray in SC_W_AFTER..SLOT_WORDS {
            let mut w = [0u64; SLOT_WORDS];
            w[SC_W_COUNT] = 2;
            w[stray] = 1;
            let ((a, la), (b, lb)) = (Sc::from_words(&w), old_from_words(&w));
            assert!(same(&a, &b) && la == lb && !la, "stray word {stray}");
        }
        let mut w = [0u64; SLOT_WORDS];
        w[7] = 1;
        let ((a, la), (b, lb)) = (Sc::from_words(&w), old_from_words(&w));
        assert!(same(&a, &b) && la == lb && !la, "scalar word 7");
        let mut w = [0u64; SLOT_WORDS];
        w[SC_W_COUNT] = 2;
        w[SC_W_REFILLS + 5] = 9;
        let ((a, la), (b, lb)) = (Sc::from_words(&w), old_from_words(&w));
        assert!(same(&a, &b) && la == lb && !la, "a refill word past the count");
        // random garbage: both codecs agree on the value and on legality
        let mut seed = 0xC0DE_C0DE_1234_5678u64;
        let mut legal_seen = 0u32;
        for _ in 0..200_000u32 {
            let mut w = [0u64; SLOT_WORDS];
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let n = (seed >> 33) as usize % 19;
            w[SC_W_COUNT] = n as u64;
            for (i, x) in w.iter_mut().enumerate().take(SC_W_COUNT) {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                *x = if i == 7 || (i >= SC_W_REFILLS && i - SC_W_REFILLS >= n) { 0 } else { seed >> 7 };
            }
            if seed % 5 == 0 {
                let k = (seed >> 11) as usize % SLOT_WORDS;
                w[k] ^= 1u64 << ((seed >> 20) % 64);
            }
            let (a, la) = Sc::from_words(&w);
            let (b, lb) = old_from_words(&w);
            assert!(same(&a, &b) && la == lb, "random slot {w:?}");
            if la {
                legal_seen += 1;
                assert_eq!(a.to_words(), old_to_words(&a));
                let (c, lc) = Sc::from_words(&a.to_words());
                assert!(lc && same(&c, &a));
            }
        }
        assert!(legal_seen > 1000, "the legal branch was exercised ({legal_seen} slots)");
        assert!(n_checked > 1000);
    }

    /// **A scheduling context's refill array is fixed: a longer list is REFUSED and nothing changes** (never truncated, never a refill dropped silently). The self-heal repair
    /// writes a child list back through `set_children`, so this is what a guarded copy claiming more refills than the array holds meets.
    /// Planted fault: the overflow is truncated to the array and accepted -> this goes RED.
    #[test]
    fn a_refill_list_longer_than_the_array_is_refused_and_changes_nothing() {
        let mut sc = Sc::full(3, 10, 7);
        let before = sc.children().to_vec();
        assert_eq!(before, [7, 3]);
        let long: alloc::vec::Vec<u64> = (1..=(SC_REFILL_WORDS as u64 + 2)).collect();
        assert!(!sc.set_children(&long), "a list longer than the array is refused");
        assert_eq!(sc.children(), &before[..], "and the record is unchanged");
        let full: alloc::vec::Vec<u64> = (1..=SC_REFILL_WORDS as u64).collect();
        assert!(sc.set_children(&full), "exactly the array fits");
        assert_eq!(sc.children(), &full[..]);
        assert!(sc.set_children(&[]), "an empty list is a list");
        assert!(sc.children().is_empty());
    }

    /// The queue conversion as it was before F29 (iterator chains: `chunks_exact` / `chunks_exact_mut` / `map_or`), kept as the REFERENCE the counted-loop code must equal.
    fn old_queue(sc: &Sc) -> Option<synthyrion_sched_rt::sporadic::Refills> {
        let w = sc.refill_words();
        if w.len() % 2 != 0 {
            return None;
        }
        let mut parts = [(0u64, 0u64); synthyrion_sched_rt::sporadic::MAX_REFILLS];
        for (slot, c) in parts.iter_mut().zip(w.chunks_exact(2)) {
            if let [release, amount] = c {
                *slot = (*release, *amount);
            }
        }
        synthyrion_sched_rt::sporadic::Refills::from_parts(sc.budget, sc.period, parts.get(..w.len() / 2).unwrap_or(&[]))
    }

    fn old_scalars(sc: &Sc) -> [u64; 8] {
        [sc.budget, sc.period, sc.consumed, sc.core.map_or(0, |c| c.wrapping_add(1)), sc.task.map_or(0, |t| t.wrapping_add(1)), sc.owner.map_or(0, |t| t.wrapping_add(1)), sc.notif.map_or(0, |n| n.wrapping_add(1)), 0]
    }

    /// **The counted queue conversion, the explicit-match `available` and the named scalar words equal the old iterator code** for every refill count 0..=16 with distinct words (a corrupt odd
    /// count included), every None/Some combination of the optional fields at their extremes, and `set_queue` writes back what `queue` read. Planted fault: `plant_f29_sc_queue_short` (the
    /// queue copy loop stops one pair early) -> RED.
    #[test]
    fn the_counted_queue_and_the_scalar_words_equal_the_old_iterator_code() {
        let opts = [None, Some(0u64), Some(1), Some(u64::MAX)];
        let mut checked = 0u64;
        for count in 0..=RW {
            for &core in &opts {
                for &task in &opts {
                    for &notif in &opts {
                        let mut sc = Sc::full(100, 1000, 7);
                        sc.core = core;
                        sc.task = task;
                        sc.owner = notif;
                        sc.notif = task;
                        let words: Vec<u64> = (0..count).map(|i| (i as u64 + 1) * 3).collect();
                        let ok = sc.set_refill_words(&words);
                        assert!(ok, "{count} words fit");
                        assert_eq!(sc.scalars(), old_scalars(&sc), "scalars core={core:?} task={task:?}");
                        assert_eq!(sc.queue(), old_queue(&sc), "queue with {count} words");
                        assert_eq!(sc.available(50), old_queue(&sc).map_or(0, |q| q.available(50)), "available with {count} words");
                        if let Some(q) = sc.queue() {
                            let mut back = sc.clone();
                            back.set_queue(&q);
                            assert_eq!(back.refill_words(), sc.refill_words(), "set_queue writes back exactly what queue read ({count} words)");
                        }
                        // the id u64::MAX has no word (it reads as 0 = none, as it always did): it is compared above but does not round-trip
                        if [sc.core, sc.task, sc.owner, sc.notif].contains(&Some(u64::MAX)) {
                            checked += 1;
                            continue;
                        }
                        let mut round = Sc::full(0, 0, 0);
                        assert!(round.set_scalars(&sc.scalars()));
                        assert_eq!((round.core, round.task, round.owner, round.notif), (sc.core, sc.task, sc.owner, sc.notif), "scalars round-trip");
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 1000, "{checked}");
        // VALID queues of every length 1..=MAX_REFILLS (the words above are mostly invalid queues, which both versions refuse): the queue read back has exactly k entries
        for k in 1..=synthyrion_sched_rt::sporadic::MAX_REFILLS {
            let mut sc = Sc::full(10 * k as u64, 1000, 0);
            let words: Vec<u64> = (0..k).flat_map(|i| [i as u64 * 5, 10]).collect();
            assert!(sc.set_refill_words(&words));
            let q = sc.queue().expect("a valid queue");
            assert_eq!(q.entries().len(), k, "all {k} pairs were copied");
            assert_eq!(Some(q.clone()), old_queue(&sc));
            let mut back = sc.clone();
            back.set_queue(&q);
            assert_eq!(back.refill_words(), &words[..], "set_queue writes all {k} pairs back");
        }
    }
}
