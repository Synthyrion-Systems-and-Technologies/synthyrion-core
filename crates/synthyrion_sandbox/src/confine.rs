// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Default-deny filesystem confinement (formerly the standalone `synthyrion_confine` crate; merged into
//! `synthyrion_sandbox` 2026-09-24, owner ruling K17 / #25).
//!
//! **Every folder is a secure folder.** There is no single privileged "secure directory" that matters more
//! than the rest; instead every directory is a jail. A subject — a process — is bound to a *home* directory
//! and may act freely only **within its own subtree**. Touching anything *outside* that subtree requires an
//! explicit **grant** (the added security), which also covers the granted directory's own subtree.
//!
//! This mirrors two patterns already in the OS: `synthyrion_proc`'s per-process `root`, and the kernel's
//! driver-grant model (a capability must be handed out; nothing is ambient). Access that is neither
//! in-subtree nor granted returns [`Access::NeedsElevation`] — never a silent allow.
//!
//! Directories form a tree of opaque [`DirId`]s (the VFS assigns them — an inode or path hash). The module is
//! pure policy; the VFS enforces the decision. Part of `synthyrion_sandbox`'s `no_std`, `#![forbid(unsafe_code)]` crate.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// An opaque directory identity assigned by the filesystem (e.g. an inode number or a path hash).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DirId(pub u64);

/// The confinement ruling on an access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// Permitted — the target is within the subject's own subtree, or an explicit grant covers it.
    Allowed,
    /// Refused without added security — the target is outside the subject's directory structure and no
    /// grant covers it. The VFS must demand elevation before proceeding.
    NeedsElevation,
}

/// The maximum directory depth walked when testing containment — a guard against a malformed parent chain
/// (a cycle) turning a lookup into an infinite loop.
const MAX_DEPTH: usize = 4096;

/// The confinement map: the directory tree plus explicit cross-subtree grants.
#[derive(Default)]
pub struct Confinement {
    parent: BTreeMap<u64, u64>,  // dir -> parent; a root maps to itself
    // (subject_home, granted_dir): home may reach granted_dir and its subtree. STRICTLY ASCENDING, no
    // duplicates -- `grant` and `revoke` are the only writers and both keep that. A sorted `Vec` and not a
    // `BTreeSet<(u64, u64)>`: that instantiation was 4,260 B of btree code in the disk-slot kernel
    // (`boot_legacy/kernel_legacy`, v0 link map at 63701f522) and no other crate in that image shares it.
    // Insert/remove are O(n) moves where the set was O(log n); lookup is the same binary search.
    grants: Vec<(u64, u64)>,
}

impl Confinement {
    pub fn new() -> Self {
        Confinement::default()
    }

    /// Register a root directory (its own parent).
    pub fn add_root(&mut self, dir: DirId) {
        self.parent.insert(dir.0, dir.0);
    }

    /// Register `dir` as a child of `parent`. (Register parents before children.)
    pub fn add_dir(&mut self, dir: DirId, parent: DirId) {
        self.parent.insert(dir.0, parent.0);
    }

    /// Whether `target` lies within `ancestor`'s subtree (inclusive) by walking parents up to a root.
    fn is_within(&self, ancestor: u64, target: u64) -> bool {
        let mut cur = target;
        for _ in 0..MAX_DEPTH {
            if cur == ancestor {
                return true;
            }
            match self.parent.get(&cur) {
                Some(&p) if p != cur => cur = p, // step up
                _ => return false,               // reached a root (self-parent) or an unregistered dir
            }
        }
        false
    }

    /// Grant `home` the right to reach `target` (and everything under it) — the "added security" that lets a
    /// subject act outside its own directory structure.
    pub fn grant(&mut self, home: DirId, target: DirId) {
        let key = (home.0, target.0);
        if let Err(i) = self.grants.binary_search(&key) {
            // `i <= len` by `binary_search`'s `Err` contract. Already present: nothing to do, as the set did.
            self.grants.insert(i, key);
        }
    }

    /// Revoke a previously issued grant.
    pub fn revoke(&mut self, home: DirId, target: DirId) {
        if let Ok(i) = self.grants.binary_search(&(home.0, target.0)) {
            // `i < len` by `binary_search`'s `Ok` contract. Absent: nothing to do, as the set did.
            self.grants.remove(i);
        }
    }

    /// Decide whether the subject rooted at `home` may act on `target`.
    pub fn access(&self, home: DirId, target: DirId) -> Access {
        if self.is_within(home.0, target.0) {
            return Access::Allowed; // inside its own directory structure — free
        }
        // Otherwise only an explicit grant (covering target or an ancestor of target) admits it.
        // The grants for `home` are one contiguous run, starting at the first entry whose home is not below
        // it -- the same entries, in the same order, that `range((home, 0)..=(home, MAX))` yielded.
        let first = self.grants.partition_point(|&(h, _)| h < home.0);
        for &(h, g) in self.grants.get(first..).unwrap_or(&[]) {
            if h != home.0 {
                break; // past the run
            }
            if self.is_within(g, target.0) {
                return Access::Allowed;
            }
        }
        Access::NeedsElevation
    }

    /// Convenience: is the access permitted outright?
    pub fn may(&self, home: DirId, target: DirId) -> bool {
        self.access(home, target) == Access::Allowed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // A small tree:  root(1) ├─ home(2) ─ sub(3) ─ deep(4)
    //                        └─ other(5) ─ othersub(6)
    fn tree() -> Confinement {
        let mut c = Confinement::new();
        c.add_root(DirId(1));
        c.add_dir(DirId(2), DirId(1));
        c.add_dir(DirId(3), DirId(2));
        c.add_dir(DirId(4), DirId(3));
        c.add_dir(DirId(5), DirId(1));
        c.add_dir(DirId(6), DirId(5));
        c
    }

    #[test]
    fn a_subject_acts_freely_within_its_own_subtree() {
        let c = tree();
        let home = DirId(2);
        assert!(c.may(home, DirId(2)), "its own directory");
        assert!(c.may(home, DirId(3)), "a child");
        assert!(c.may(home, DirId(4)), "a deep descendant");
    }

    #[test]
    fn reaching_outside_needs_elevation() {
        let c = tree();
        let home = DirId(2);
        assert_eq!(c.access(home, DirId(5)), Access::NeedsElevation, "a sibling subtree");
        assert_eq!(c.access(home, DirId(6)), Access::NeedsElevation, "inside a sibling subtree");
        assert_eq!(c.access(home, DirId(1)), Access::NeedsElevation, "the parent/root above it");
    }

    #[test]
    fn a_grant_opens_a_specific_external_subtree_and_revoke_closes_it() {
        let mut c = tree();
        let home = DirId(2);
        assert_eq!(c.access(home, DirId(6)), Access::NeedsElevation);
        c.grant(home, DirId(5)); // added security: reach the `other` subtree
        assert!(c.may(home, DirId(5)), "the granted directory");
        assert!(c.may(home, DirId(6)), "and its subtree");
        assert!(!c.may(home, DirId(1)), "the grant does not leak upward to the root");
        c.revoke(home, DirId(5));
        assert_eq!(c.access(home, DirId(6)), Access::NeedsElevation, "revoked");
    }

    #[test]
    fn grants_are_per_subject() {
        let mut c = tree();
        c.grant(DirId(2), DirId(5));
        assert!(c.may(DirId(2), DirId(5)));
        assert_eq!(c.access(DirId(3), DirId(5)), Access::NeedsElevation, "a different home has no grant");
    }

    /// THE PREVIOUS IMPLEMENTATION, kept VERBATIM apart from its name, so the equivalence below is against
    /// the code that shipped and not against a restatement of it.
    #[derive(Default)]
    struct OldConfinement {
        parent: BTreeMap<u64, u64>,
        grants: alloc::collections::BTreeSet<(u64, u64)>,
    }
    impl OldConfinement {
        fn add_dir(&mut self, dir: DirId, parent: DirId) {
            self.parent.insert(dir.0, parent.0);
        }
        fn is_within(&self, ancestor: u64, target: u64) -> bool {
            let mut cur = target;
            for _ in 0..MAX_DEPTH {
                if cur == ancestor {
                    return true;
                }
                match self.parent.get(&cur) {
                    Some(&p) if p != cur => cur = p,
                    _ => return false,
                }
            }
            false
        }
        fn grant(&mut self, home: DirId, target: DirId) {
            self.grants.insert((home.0, target.0));
        }
        fn revoke(&mut self, home: DirId, target: DirId) {
            self.grants.remove(&(home.0, target.0));
        }
        fn access(&self, home: DirId, target: DirId) -> Access {
            if self.is_within(home.0, target.0) {
                return Access::Allowed;
            }
            for &(h, g) in self.grants.range((home.0, 0)..=(home.0, u64::MAX)) {
                debug_assert_eq!(h, home.0);
                if self.is_within(g, target.0) {
                    return Access::Allowed;
                }
            }
            Access::NeedsElevation
        }
    }

    fn xorshift(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    /// The grant list against the old set's contents in order, and the strict-ascending invariant. Cheap, so it
    /// runs after EVERY operation.
    fn same_grants(new: &Confinement, old: &OldConfinement) {
        assert!(new.grants.windows(2).all(|w| w[0] < w[1]), "grants not strictly ascending: {:?}", new.grants);
        assert_eq!(new.grants, old.grants.iter().copied().collect::<Vec<_>>());
    }

    /// Every observable compared, not a sample: the grants (above) and `access` for EVERY (home, target) pair over
    /// the id space. EXPENSIVE when the random forest drew a cycle -- each such `is_within` walks all `MAX_DEPTH`
    /// steps -- so the sequence test runs it every `FULL_EVERY` operations and at the end, not after each one. A
    /// first version ran it after every operation and took 224 s of a debug `cargo test`, which every lane running
    /// the suite would have paid.
    fn same(new: &Confinement, old: &OldConfinement, ids: &[u64]) {
        same_grants(new, old);
        for &h in ids {
            for &t in ids {
                assert_eq!(new.access(DirId(h), DirId(t)), old.access(DirId(h), DirId(t)), "access({h}, {t})");
            }
        }
    }

    #[test]
    fn grants_as_a_sorted_vec_agree_with_the_btreeset_implementation_after_every_operation() {
        // THE ID SPACE INCLUDES THE EDGES a range bound or a partition point gets wrong: 0 and u64::MAX as
        // both homes and targets, and u64::MAX - 1 beside it. A small space so grants collide and revokes hit.
        let ids: [u64; 10] = [0, 1, 2, 3, 4, 5, 6, 7, u64::MAX - 1, u64::MAX];
        for seed in [1u64, 0x9E37_79B9_7F4A_7C15, 0xDEAD_BEEF, 7, u64::MAX] {
            let mut s = seed;
            let (mut new, mut old) = (Confinement::new(), OldConfinement::default());
            // A random forest, INCLUDING a 2-cycle (a malformed chain `is_within` must survive) when the
            // draw produces one: parents are drawn from the same space with no ordering constraint.
            for &d in &ids {
                let p = ids[(xorshift(&mut s) % ids.len() as u64) as usize];
                new.add_dir(DirId(d), DirId(p));
                old.add_dir(DirId(d), DirId(p));
            }
            same(&new, &old, &ids);
            const FULL_EVERY: usize = 25;
            for step in 1..=600 {
                let r = xorshift(&mut s);
                let h = ids[(r % ids.len() as u64) as usize];
                let t = ids[((r >> 16) % ids.len() as u64) as usize];
                if (r >> 40).is_multiple_of(3) {
                    new.revoke(DirId(h), DirId(t));
                    old.revoke(DirId(h), DirId(t));
                } else {
                    new.grant(DirId(h), DirId(t));
                    old.grant(DirId(h), DirId(t));
                }
                same_grants(&new, &old);
                if step % FULL_EVERY == 0 {
                    same(&new, &old, &ids);
                }
            }
            same(&new, &old, &ids);
        }
    }

    #[test]
    fn a_grant_run_at_the_top_and_bottom_of_the_home_space_is_found_and_bounded() {
        // Homes 0 and u64::MAX each own a run at an END of the vector -- where `partition_point` returns 0
        // or `len`, and where a run that did not `break` would read a neighbour's grants.
        let mut c = Confinement::new();
        for d in [0u64, 10, 11, u64::MAX] {
            c.add_root(DirId(d));
        }
        c.grant(DirId(u64::MAX), DirId(11));
        c.grant(DirId(0), DirId(10));
        c.grant(DirId(0), DirId(10)); // a duplicate is a no-op, as it was in the set
        assert_eq!(c.grants, alloc::vec![(0, 10), (u64::MAX, 11)]);
        assert!(c.may(DirId(0), DirId(10)) && !c.may(DirId(0), DirId(11)), "home 0 reads only its own run");
        assert!(c.may(DirId(u64::MAX), DirId(11)) && !c.may(DirId(u64::MAX), DirId(10)), "and so does home MAX");
        assert_eq!(c.access(DirId(5), DirId(10)), Access::NeedsElevation, "a home with no run, between two runs");
        c.revoke(DirId(0), DirId(10));
        c.revoke(DirId(0), DirId(10)); // revoking an absent grant is a no-op, as it was
        assert_eq!(c.grants, alloc::vec![(u64::MAX, 11)]);
    }
}
