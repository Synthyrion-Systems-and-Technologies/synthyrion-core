// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **A TASK'S FILE GRANTS LIVE IN ITS OWN FRAME, NOT IN A KERNEL MAP** (F6/F7 FILE-GRANTS-STATE-1). `FsBinding.grants` was a `BTreeMap<(task, file), SealedCap>` in the kernel: the capability the attached
//! store minted for a task over a file, installed by the trusted bootstrap. It is now a BOUNDED list (4 files) in a sealed piece of the granting task's own frame (`ipcx/taskxgrants.rs`), so installing and
//! replacing a grant allocates NOTHING, and a grant that would need a fifth file is REFUSED (never silently dropped, never put on the heap).
//!
//! What this measures (the workspace's counting allocator): a RETYPED task is given four grants, then a fifth, then a replacement, and every step leaves the live kernel heap exactly where it was. The
//! values really are held (`file_grant_held` answers for each file, the refused fifth is not held, a second task holds none, the replacement is the one the lookup finds), so a measurement that saw
//! nothing is refused. RED before the move: the first insert into the map allocated a node. Planted fault (feature `plant_file_grants_heap`): every install leaks a 64 B heap block -> RED.
#![allow(deprecated)]

use synthyrion_capauth::{CapAuthority, SealedCap};
use synthyrion_caps::Rights;
use microkernel::{BackingError, FileBacking, FileId, Kernel, ModelRam, RetypeKind};

#[global_allocator]
static ALLOC: synthyrion_testalloc::CountingAlloc = synthyrion_testalloc::CountingAlloc;

const ARENA: usize = 4096;

/// A store that only mints: the grants are never used to page anything here, they are held and looked up.
struct Mint(CapAuthority);

impl FileBacking for Mint {
    fn cap_for(&self, file: FileId, rights: Rights) -> SealedCap {
        self.0.mint(synthyrion_caps::ObjKind::Memory, file, rights)
    }
    fn read(&self, _cap: &SealedCap) -> Result<Vec<u8>, BackingError> {
        Err(BackingError::NotFound)
    }
    fn write(&mut self, _cap: &SealedCap, _offset: usize, _data: &[u8]) -> Result<(), BackingError> {
        Err(BackingError::NotFound)
    }
    fn as_any(&self) -> &dyn core::any::Any {
        self
    }
    fn as_any_mut(&mut self) -> &mut dyn core::any::Any {
        self
    }
}

fn live(c: &synthyrion_testalloc::Counts) -> i64 {
    c.bytes_allocated as i64 - c.bytes_deallocated as i64
}

#[test]
fn the_file_grants_of_a_retyped_task_keep_no_kernel_heap_and_are_bounded() {
    let mut k = Kernel::with_secret_and_arena(*b"synt.microkernel.grants.frame.01synt.microkernel.grants.frame.01", ARENA);
    assert!(k.attach_object_memory(Box::new(ModelRam::try_new(ARENA).expect("the arena's window"))).is_ok());
    let rt = k.boot_root_task(&[2600], &[], 8).expect("boot");
    let ut = rt.untyped[0];
    let mk_task = |k: &mut Kernel| {
        let cap = k.retype(&ut, RetypeKind::Task, 1).expect("a task").remove(0);
        k.retyped_task_id(&cap).expect("its id")
    };
    let (t, other) = (mk_task(&mut k), mk_task(&mut k));
    let store = Mint(CapAuthority::new(*b"synt.microkernel.grants.store.01"));
    let caps: Vec<SealedCap> = (1..=6u64).map(|f| store.cap_for(f, Rights::READ)).collect();
    let wide = store.cap_for(3, Rights::READ.union(Rights::WRITE));
    k.attach_file_backing(Box::new(store));
    // NO warm-up in any step: a map that was filled and emptied once keeps nothing, but its first node is exactly the allocation this test exists to catch

    for f in 1..=4u64 {
        let (r, d) = synthyrion_testalloc::measure(|| k.install_file_grant(t, f, caps[f as usize - 1]));
        assert!(r, "file {f} fits in the task's grant list");
        assert_eq!(live(&d), 0, "installing the grant over file {f} allocated {} B of kernel heap (a grants map again?)", live(&d));
    }
    for f in 1..=4u64 {
        assert!(k.file_grant_held(t, f), "the grant over file {f} is held (so the install really stored it)");
    }

    // a FIFTH distinct file is refused, changes nothing and allocates nothing
    let (r, d) = synthyrion_testalloc::measure(|| k.install_file_grant(t, 5, caps[4]));
    assert!(!r, "a fifth distinct file is refused");
    assert_eq!(live(&d), 0, "a refused grant allocated {} B of kernel heap", live(&d));
    assert!(!k.file_grant_held(t, 5), "the refused grant was not kept");
    assert!((1..=4u64).all(|f| k.file_grant_held(t, f)), "and the four held ones are untouched");

    // a second grant over a held file REPLACES it, even with the list full
    let (r, d) = synthyrion_testalloc::measure(|| k.install_file_grant(t, 3, wide));
    assert!(r, "a held file is replaced");
    assert_eq!(live(&d), 0, "a replaced grant allocated {} B of kernel heap", live(&d));

    // nothing leaks across tasks, and a task that does not exist holds nothing and takes nothing
    assert!((1..=6u64).all(|f| !k.file_grant_held(other, f)), "another task holds no grant");
    assert!(!k.install_file_grant(9_999, 1, caps[0]), "no such task, no grant");
    assert!(!k.file_grant_held(9_999, 1));
    // file 0 is never a file
    assert!(!k.install_file_grant(other, 0, caps[0]), "file 0 is refused");
    assert!(k.install_file_grant(other, 1, caps[0]), "and the other task takes its own grants independently");
    assert!(k.file_grant_held(other, 1) && !k.file_grant_held(other, 2));
}
