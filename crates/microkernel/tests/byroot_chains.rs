// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! BYROOT-1 unit 1: THE LINK SCAN after every operation. A tree's table, supply and supplied chains live in its frames' own sidecars; `Kernel::table_links_verified` walks every chain of every tree (each link
//! against its check word, each chain exactly as long as its count, the tree not poisoned, every table frame recorded in the owner column as this tree's). The scan runs after each step of a scenario that maps,
//! shares, attaches, unmaps, tears a box down and builds a new one over the freed frames; the census must also see no table that did not come from a supply (`uncharged_user_tables == 0`).
//!
//! `plant_supplied_not_chained` (a table taken from the supply is left off the supplied chain) is convicted by the census line; `plant_legacy_table_owner_dropped` (the owner column is not told of a legacy tree's table frame) by the owner check.
mod kmath_admit;

use synthyrion_abi::{SealedRequest, SysResult, Syscall};
use synthyrion_appreg::KernelAdmit;
use synthyrion_caps::Rights;
use synthyrion_sandbox::confine::DirId;
use synthyrion_sandbox::ext_sandbox::Permission;
use synthyrion_sandbox::isolate::ResourceCap;
use synthyrion_sandbox::KernelPlace;
use synthyrion_sandbox::{Sandboxer, SessionBox};
use kmath_admit::sandboxed;
use microkernel::{Kernel, MAP_MODE_ANON, MAP_MODE_SHARE_ATTACH, MAP_MODE_SHARE_PUBLISH};

const PAGE: u64 = 4096;

fn call(k: &mut Kernel, id: u64, args: [u64; 4]) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::MapMemory, cap, args })
}

fn unmap(k: &mut Kernel, id: u64, virt: u64) -> SysResult {
    let cap = k.sealed_task_cap(id, Rights::MAP);
    k.syscall_sealed(id, SealedRequest { call: Syscall::Unmap, cap, args: [virt, 0, 0, 0] })
}

fn scan(k: &Kernel, step: &str) {
    assert!(k.table_links_verified(), "{step}: a link, a chain count or an owner record of some tree does not verify");
    let c = k.space_heap_census().0;
    assert_eq!(c.uncharged_user_tables, 0, "{step}: a table of a user tree did not come from its supply (the supplied chain missed it)");
}

#[test]
fn the_link_scan_holds_after_every_operation_of_a_scenario() {
    let mut k = Kernel::with_secret(*b"synt.microkernel.c6.findings.v01synt.microkernel.c6.findings.v01");
    let mut sb = Sandboxer::new(DirId(1));
    let res = ResourceCap { mem_bytes: 8 << 20, cpu_shares: 100, io_bps: 1 << 20 };
    let mut boxes: Vec<SessionBox> = (0..4).map(|_| sb.open_session(&[Permission::Storage], &[Permission::Storage], res)).collect();
    let mut ids = vec![];
    for b in &boxes[..3] {
        let id = k.spawn_admitted(sandboxed(), 1);
        assert!(k.place(id, &b.placement().expect("live box")));
        ids.push(id);
    }
    let (a, b, c) = (ids[0], ids[1], ids[2]);
    scan(&k, "placed");
    // maps in several 2 MiB and 1 GiB ranges (each builds tables from the supply)
    for (i, v) in [0x4000u64, 0x40_0000, 0x4000_0000, 0x8000_0000].iter().enumerate() {
        assert_eq!(call(&mut k, a, [*v, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(*v));
        scan(&k, &format!("a maps #{i}"));
    }
    // a publishes a page to b, b attaches it at another range (a table for the attach too)
    let sid = match call(&mut k, a, [0x4000, PAGE, MAP_MODE_SHARE_PUBLISH, b]) {
        SysResult::Ok(id) => id,
        other => panic!("publish: {other:?}"),
    };
    scan(&k, "publish");
    assert_eq!(call(&mut k, b, [0x20_0000, PAGE, MAP_MODE_SHARE_ATTACH, sid]), SysResult::Ok(0x20_0000));
    scan(&k, "attach");
    assert_eq!(call(&mut k, c, [0x4000, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(0x4000));
    scan(&k, "c maps");
    assert_eq!(unmap(&mut k, a, 0x40_0000), SysResult::Ok(PAGE));
    scan(&k, "a unmaps");
    assert_eq!(unmap(&mut k, b, 0x20_0000), SysResult::Ok(PAGE));
    scan(&k, "b unmaps the attach");
    // tear a box down, then build a new one over the frames that came back
    assert!(sb.close(&mut boxes[1]));
    assert!(k.dispose(&boxes[1].disposal().expect("scrubbed")), "the tree is collected");
    scan(&k, "a box disposed");
    let d = k.spawn_admitted(sandboxed(), 1);
    assert!(k.place(d, &boxes[3].placement().expect("live box")));
    for v in [0x4000u64, 0x40_0000, 0x4000_0000] {
        assert_eq!(call(&mut k, d, [v, PAGE, MAP_MODE_ANON, 0]), SysResult::Ok(v));
        scan(&k, "new box maps over reclaimed frames");
    }
    assert!(sb.close(&mut boxes[0]));
    assert!(k.dispose(&boxes[0].disposal().expect("scrubbed")), "the first tree is collected");
    scan(&k, "the owner box disposed");
}
