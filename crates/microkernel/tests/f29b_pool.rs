// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
#![allow(deprecated)]
//! F29B (PREEMPTIBLE-LONG-OPS-1), ept_map_frame plan unit P: a colour domain's frame pool has a source-constant length cap (`MAX_COLOUR_POOL`), so the `contains` / `retain` / `push` the free path
//! does on it cost a bounded number of steps. A donation that would take the pool past the cap is refused WHOLE (`Invalid`) and changes nothing. Plant: `plant_f29b_pool_cap_unchecked`.
use synthyrion_abi::SysResult;
use synthyrion_caps::Rights;
use microkernel::{Kernel, MAX_COLOUR_POOL};

const P1: u64 = 0xA000_0000;
const ARENA: u64 = 0x1000_0000;

fn frames_with(colours: &[u64], n: usize, from: u64) -> Vec<u64> {
    (from..).map(|i| ARENA + i * 4096).filter(|a| colours.contains(&((a >> 12) & 3))).take(n).collect()
}

#[test]
fn a_donation_past_the_pool_cap_is_refused_whole_and_the_pool_is_unchanged() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.f29b.pool.test1synt.microkernel.f29b.pool.test1");
    let (sp, sb) = (k.sealed_spawn_cap(Rights::WRITE), k.sealed_sandbox_cap(Rights::WRITE));
    let t = k.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k.place_authorized(&sb, t, P1), Ok(true));
    assert!(k.set_colour_bits(2));
    assert_eq!(k.set_domain_colours(P1, 0b0011), Ok(()));
    let auth = k.sealed_schedule_cap(Rights::WRITE);
    let all = frames_with(&[0, 1], MAX_COLOUR_POOL + 8, 0);
    // exactly the cap is accepted
    assert_eq!(k.donate_colour_frames(&auth, P1, &all[..MAX_COLOUR_POOL]), SysResult::Ok(MAX_COLOUR_POOL as u64));
    assert_eq!(k.colour_pool_free(P1), MAX_COLOUR_POOL);
    // one more frame is past the cap: refused, nothing changes
    assert_eq!(k.donate_colour_frames(&auth, P1, &all[MAX_COLOUR_POOL..MAX_COLOUR_POOL + 1]), SysResult::Invalid, "a donation past MAX_COLOUR_POOL");
    assert_eq!(k.colour_pool_free(P1), MAX_COLOUR_POOL, "the refused donation changed the pool");
    // and a single batch bigger than the cap is refused whole too (a fresh domain)
    let mut k2 = Kernel::with_secret(*b"synt.microkernel.f29b.pool.test2synt.microkernel.f29b.pool.test2");
    let (sp, sb) = (k2.sealed_spawn_cap(Rights::WRITE), k2.sealed_sandbox_cap(Rights::WRITE));
    let t = k2.spawn_authorized(&sp, true, 1).expect("a parked task");
    assert_eq!(k2.place_authorized(&sb, t, P1), Ok(true));
    assert!(k2.set_colour_bits(2));
    assert_eq!(k2.set_domain_colours(P1, 0b0011), Ok(()));
    let auth2 = k2.sealed_schedule_cap(Rights::WRITE);
    assert_eq!(k2.donate_colour_frames(&auth2, P1, &all), SysResult::Invalid, "one batch past the cap");
    assert_eq!(k2.colour_pool_free(P1), 0);
}
