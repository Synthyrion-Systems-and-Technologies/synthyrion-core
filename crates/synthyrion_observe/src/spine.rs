// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_observe` **on the ordering authority** — validator plan stage 4.
//!
//! # The hole in THIS crate, and why it is the sharpest one in the tree
//!
//! [`Observatory::fire`] returns `false` and records **nothing** when the probe is unknown or detached.
//! That is the correct behaviour for the statistic — a detached probe must cost a lookup and a bool —
//! but it means the observability layer's own coverage is invisible: a stream from a machine where
//! every probe was quietly detached is byte-identical to a stream from a machine where nothing
//! happened. `SYNTHYRION_SECURITY_ARCHITECTURE_RULINGS_2026-08-07.md` §4 names exactly this:
//!
//! > **a shed policy must be honest about what it dropped.**
//!
//! [`Observatory::fire_sequenced`] therefore takes a position **whether or not the probe is
//! attached**, and commits [`Withheld::PolicyExcluded`] when it is not. Reduced observability becomes
//! a countable, ordered fact instead of an absence — and an attacker who detaches probes before acting
//! produces a record that says so, in order, rather than a quiet gap.
//!
//! This is the [`synthyrion_seqspine::Commitment::Withheld`] arm doing the job it was built for: **the
//! order survives when the content does not exist at all.**

use alloc::vec::Vec;

use synthyrion_seqspine::{ChainHash, Commitment, Entry, LogId, SeqSpine, Withheld};

use crate::{Observatory, ProbeId};

/// The log this crate's records are filed under.
pub const LOG: LogId = LogId::KERNEL;

/// Domain tag — see `synthyrion_diag::spine::CTX` for why every producer digests under its own.
pub const CTX: &[u8] = b"synt-observe/spine/v1";

/// SHA-512 over a fixed-width, domain-separated encoding of one probe firing.
///
/// The sample `value` is a magnitude, never a payload: this crate measures latencies, allocation sizes
/// and drop counts. There is no field here into which a keystroke could be put, which is WD-L1 holding
/// at this producer for the same structural reason it holds in `synthyrion_evstream::Event`.
pub fn digest(id: ProbeId, value: u64, recorded: bool) -> ChainHash {
    let mut b = Vec::with_capacity(CTX.len() + 13);
    b.extend_from_slice(CTX);
    b.extend_from_slice(&id.to_be_bytes());
    b.extend_from_slice(&value.to_be_bytes());
    b.push(u8::from(recorded));
    synthyrion_seqspine::chain_hash(&b)
}

impl Observatory {
    /// Fire a probe **and take its position in the global order**, in one call.
    ///
    /// A probe that is unknown or detached still takes a position, committed as
    /// [`Withheld::PolicyExcluded`] — *the event happened, this deployment chose to keep nothing about
    /// it*. That is a disclosure; the previous behaviour was a hole.
    ///
    /// `withhold` is the caller's own content policy and is honoured on top: passing `Some(reason)`
    /// withholds even an attached probe's sample, which is how a content-free deployment is expressed.
    /// The returned `bool` is exactly [`Observatory::fire`]'s — this method changes what is *recorded*,
    /// never what is *measured*.
    pub fn fire_sequenced(
        &mut self,
        spine: &mut SeqSpine,
        withhold: Option<Withheld>,
        id: ProbeId,
        value: u64,
    ) -> (bool, Option<Entry>) {
        let recorded = self.fire(id, value);
        // A detached probe has no content to commit, and the reason is a policy one: the deployment
        // chose not to collect it. `PolicyExcluded` is that reason by name — never `Shed`, which would
        // claim load pressure that did not happen.
        let w = if recorded { withhold } else { Some(Withheld::PolicyExcluded) };
        let c = Commitment::for_record(digest(id, value, recorded), w);
        (recorded, spine.issue(LOG, c))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_seqspine::{verify_order, Origin};

    #[test]
    fn a_detached_probe_takes_a_position_and_keeps_nothing() {
        let mut spine = SeqSpine::new(1);
        let mut o = Observatory::new();
        o.register(7, "syscall_latency_ns");
        // Registered but NOT enabled — the state `fire` reports as `false` and records nothing.
        let (recorded, e) = o.fire_sequenced(&mut spine, None, 7, 4096);
        assert!(!recorded, "the statistic is unchanged: a detached probe collects nothing");
        let e = e.expect("sequence space");
        assert_eq!(e.commit, Commitment::Withheld(Withheld::PolicyExcluded));
        assert_eq!(spine.withheld(Withheld::PolicyExcluded), 1, "and the drop is COUNTED");
    }

    #[test]
    fn an_unknown_probe_is_a_disclosure_rather_than_an_absence() {
        let mut spine = SeqSpine::new(2);
        let mut o = Observatory::new();
        let (recorded, e) = o.fire_sequenced(&mut spine, None, 999, 1);
        assert!(!recorded);
        assert!(e.is_some(), "an unregistered probe point is still an event that occurred");
    }

    #[test]
    fn an_attached_probe_retains_and_an_all_withheld_run_still_orders() {
        let mut spine = SeqSpine::new(3);
        let mut o = Observatory::new();
        o.register(1, "alloc_bytes");
        o.enable(1, true);
        let (recorded, e) = o.fire_sequenced(&mut spine, None, 1, 64);
        assert!(recorded);
        assert!(e.expect("sequence space").commit.is_retained());

        let mut out = alloc::vec![e.unwrap()];
        for i in 0..5u64 {
            let (_, e) = o.fire_sequenced(&mut spine, Some(Withheld::Redacted), 1, i);
            out.push(e.expect("sequence space"));
        }
        let r = verify_order(Origin::Genesis { spine: 3 }, &out);
        assert!(r.ok(), "{:?}", r.faults);
        assert_eq!(r.retained, 1);
        assert_eq!(r.withheld, 5);
    }
}
