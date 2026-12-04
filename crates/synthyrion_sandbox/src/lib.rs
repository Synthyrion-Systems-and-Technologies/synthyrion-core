// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — session sandbox composition (`synthyrion_sandbox`).
//!
//! **Merged crate (2026-09-24, owner ruling K17 / #25 / FL-Q6):** this crate is now the SOLE owner of
//! all five former sandbox crates. [`ext_sandbox`], [`isolate`], [`confine`] and [`unisandbox`] are the
//! full implementations that used to live in the standalone `synthyrion_ext_sandbox`, `synthyrion_isolate`,
//! `synthyrion_confine` and `synthyrion_unisandbox` crates; those four crates still exist in the workspace as thin
//! re-export shims over these modules (SUPERSEDED, never deleted — every dependent that has not yet been
//! repointed keeps building). New code should depend on `synthyrion_sandbox` directly and use
//! `synthyrion_sandbox::ext_sandbox`/`isolate`/`confine`/`unisandbox`.
//!
//! The isolation primitives already exist; what was missing is the *assembly* that turns them into a real
//! containment boundary. The code below (the original `synthyrion_sandbox` composition layer) is that glue — it
//! does **not** duplicate any app.
//!
//! Every browser session runs in its **own** [`SessionBox`]: a permission sandbox
//! ([`ext_sandbox::Sandbox`], a subset of the OS's rights), its own **address space**
//! ([`synthyrion_vmm::AddressSpace`], a distinct page-table root), its own **confined directory subtree**
//! ([`confine`]), and a resource **cgroup** ([`isolate::Cgroup`]).
//!
//! A sensitive site — a **bank or a purchase page** — does not run in the browser's box. It gets a
//! [`SessionBox::open_sensitive`] **sub-sandbox** with, on top of a permission subset of its parent:
//!   * **Memory isolation** — a fresh address space whose root differs from the parent's, so a secret the
//!     banking box maps is *unaddressable* from the browser (proven by translation, not assertion).
//!   * **HDD isolation** — a distinct confined subtree; [`Sandboxer::can_reach`] shows the parent cannot
//!     reach the banking box's files and vice versa.
//!   * **Unshared mount and PID namespaces** ([`isolate`]) and its own cgroup. Both, not just mount:
//!     `synthyrion_policy`'s `SandboxNamespaceUnshare` control states its failure mode as "a session box shares
//!     the host's mount **and PID** view", and a control that names PID has to unshare PID.
//!
//! On teardown [`Sandboxer::close`] **actually tears the box down**: every mapping in its address space is
//! dropped, every permission it held is surrendered, and every cross-box grant naming it is revoked. It is
//! one-shot ([`SessionBox::is_scrubbed`] reports the state) and strictly local — closing one box leaves
//! every other box bit-for-bit unchanged. Pure policy; the kernel binds real frames/mounts and does the
//! physical wipe. `no_std` + `alloc`, `#![forbid(unsafe_code)]`.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

extern crate alloc;

use alloc::vec::Vec;

pub mod confine;
pub mod ext_sandbox;
pub mod isolate;
pub mod unisandbox;

use confine::{Confinement, DirId};
use ext_sandbox::{Permission, Sandbox};
use isolate::{Cgroup, NamespaceSet, NsAllocator, ResourceCap};
use synthyrion_vmm_host::{AddressSpace, HostSpace};

/// A unique handle for a session box within one [`Sandboxer`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct BoxId(pub u32);

/// One isolated session: permissions + its own address space, confined directory, namespaces, and cgroup.
pub struct SessionBox {
    id: BoxId,
    parent: Option<BoxId>,
    sandbox: Sandbox,
    aspace: AddressSpace,
    home: DirId,
    ns: NamespaceSet,
    cgroup: Cgroup,
    sensitive: bool,
    scrubbed: bool,
}

impl SessionBox {
    pub fn id(&self) -> BoxId {
        self.id
    }
    pub fn parent(&self) -> Option<BoxId> {
        self.parent
    }
    pub fn is_sensitive(&self) -> bool {
        self.sensitive
    }
    pub fn home(&self) -> DirId {
        self.home
    }
    /// The box's address-space root — distinct for every box.
    pub fn aspace_root(&self) -> u64 {
        self.aspace.root()
    }
    /// Whether this box may exercise `perm` (its sandbox is a strict subset of its parent's / the OS's).
    pub fn may(&self, perm: &Permission) -> bool {
        self.sandbox.may(perm)
    }
    /// Mutable access to the box's own address space (map/translate its private pages).
    pub fn address_space(&mut self) -> &mut AddressSpace {
        &mut self.aspace
    }
    pub fn cgroup(&mut self) -> &mut Cgroup {
        &mut self.cgroup
    }
    pub fn namespaces(&self) -> &NamespaceSet {
        &self.ns
    }
    /// Whether this box has been torn down by [`Sandboxer::close`]. Before this existed, `close` set a
    /// private flag that nothing could read and nothing acted on — the RAM-scrub claim was unobservable.
    pub fn is_scrubbed(&self) -> bool {
        self.scrubbed
    }
}

/// **UNFORGEABLE PROOF OF A LIVE SANDBOX** — the placement token (G-B,
/// `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §3.7).
///
/// # The hole this closes
///
/// `requires_sandbox` was written by everything and enforced by nothing: `synthyrion_admit` computed it,
/// `synthyrion_proc::fork` inherited it, `exec_admitted` updated it — and no process, task, or image was
/// ever placed in a [`SessionBox`] because of it. It was a field, not a boundary.
///
/// # The shape, and why it is a type rather than a check
///
/// Private fields, no public constructor, minted **only** by [`SessionBox::placement`], and only
/// while the box is un-scrubbed. This is the same construction as `synthyrion_appreg::Admitted` (a caller
/// holding a refusal cannot construct the argument) and `wasm_host::run_admitted`: the wrong thing —
/// scheduling a confined subject with no sandbox to host it — is not a branch someone could forget
/// to write, it is an argument that cannot be produced. `synthyrion_task::place` and `synthyrion_proc::place`
/// demand this token, and it is the ONLY way a parked confined subject becomes runnable.
///
/// The token carries the box's address-space root so the consumer runs the subject **in the box's
/// address space**, not one the caller chose — carrying only a yes/no would repeat the `Admitted`
/// limitation this standard names (a boolean with no object binding).
///
/// # The snapshot residue, CLOSED 2026-08-06 — the token now borrows the box it certifies
///
/// This WAS an owned snapshot: minted while the box lived, it survived [`Sandboxer::close`] and
/// went on asserting "this box can host" about a box that no longer existed — the residue PART
/// XVIII carried open. Now the token holds a `PhantomData<&'a SessionBox>` borrow of the box that
/// minted it, and [`Sandboxer::close`] demands `&mut SessionBox`, so **holding a `Placement`
/// across teardown is a compile error, not a runtime discipline**. Same construction as the mint
/// gate itself: the wrong thing is not a branch to forget, it is a program that does not build.
///
/// The guard is pinned by the compiler in both directions — this refuses to compile, and MUST
/// (revert the lifetime and this doctest goes red, which is the pin's kill):
///
/// ```compile_fail
/// use synthyrion_sandbox::confine::DirId;
/// use synthyrion_sandbox::isolate::ResourceCap;
/// let mut sb = synthyrion_sandbox::Sandboxer::new(DirId(1));
/// let mut s = sb.open_session(&[], &[], ResourceCap { mem_bytes: 1 << 20, cpu_shares: 1, io_bps: 1 });
/// let p = s.placement().expect("live");
/// sb.close(&mut s); // ERROR: `s` is borrowed by `p` — a Placement cannot outlive its box
/// let _root = p.aspace_root(); // the use that would have run a subject in a dead box's space
/// ```
///
/// ...and the same sequence WITHOUT the use after teardown still compiles (non-vacuity — the
/// borrow ends where the token's life does):
///
/// ```
/// use synthyrion_sandbox::confine::DirId;
/// use synthyrion_sandbox::isolate::ResourceCap;
/// let mut sb = synthyrion_sandbox::Sandboxer::new(DirId(1));
/// let mut s = sb.open_session(&[], &[], ResourceCap { mem_bytes: 1 << 20, cpu_shares: 1, io_bps: 1 });
/// let p = s.placement().expect("live");
/// let _root = p.aspace_root();
/// sb.close(&mut s); // fine: `p` is done
/// ```
pub struct Placement<'a> {
    root: u64,
    box_id: BoxId,
    /// The borrow that makes teardown-while-held unrepresentable. Zero-sized; the root and box id
    /// still travel by value exactly as before.
    _live: core::marker::PhantomData<&'a SessionBox>,
}

impl Placement<'_> {
    /// The address-space root of the hosting box — the CR3 the placed subject runs under.
    pub fn aspace_root(&self) -> u64 {
        self.root
    }
    /// Which box hosts the subject.
    pub fn box_id(&self) -> BoxId {
        self.box_id
    }
}

impl SessionBox {
    /// Mint proof that this box can host a confined subject — `None` once the box is scrubbed.
    ///
    /// The refusal after teardown is R-3 made load-bearing: the sandbox is DISPOSABLE, and disposal
    /// must revoke the ability to host, or "run it in the box we already closed" becomes a
    /// laundering step exactly like "it is on disk now" (R-2).
    pub fn placement(&self) -> Option<Placement<'_>> {
        if self.scrubbed {
            None
        } else {
            Some(Placement { root: self.aspace.root(), box_id: self.id, _live: core::marker::PhantomData })
        }
    }

    /// **UNFORGEABLE PROOF THAT THIS BOX IS DEAD** — the exact dual of [`placement`](Self::placement),
    /// and `None` until the box has actually been torn down.
    ///
    /// See [`Disposal`]. `placement` is `Some` only while the box lives and `disposal` is `Some` only
    /// once it does not, so the two tokens are **mutually exclusive by construction**: no box can ever
    /// mint both, and therefore no caller can hold proof that one address space is simultaneously
    /// hostable and collectable.
    pub fn disposal(&self) -> Option<Disposal> {
        if self.scrubbed {
            Some(Disposal { root: self.aspace.root(), box_id: self.id })
        } else {
            None
        }
    }
}

/// **UNFORGEABLE PROOF OF A DEAD SANDBOX** — the teardown token (item 3, 2026-08-06).
///
/// # The hole this closes
///
/// [`Sandboxer::close`] tore down everything *this crate* owns: the box's own [`AddressSpace`] was
/// replaced, its permissions surrendered, its reach grants revoked. But a kernel that had placed a task
/// in the box holds its **own** page-table tree keyed by that box's root, and nothing told it the box
/// had died. Measured at pristine HEAD `35569c86`, after `close` returned `true` and
/// `is_scrubbed()` reported `true`:
///
/// ```text
/// PROBE trees BEFORE    : 1
/// PROBE translate BEFORE: Some((0x10000000, PRESENT|WRITABLE|USER|NO_EXECUTE))
/// PROBE close           : true  box scrubbed=true
/// PROBE trees AFTER     : 1                 <-- the tree outlived the box
/// PROBE translate AFTER : Some((0x10000000, ...))   <-- and still resolves the same frame
/// ```
///
/// **This was retention, not confinement.** Nothing could *reach* that tree: the scrubbed box mints no
/// [`Placement`], so no new task could be placed against the root, and the placed task itself is torn
/// down with its process. But R-3 says the sandbox is **DISPOSABLE**, and a page-table tree that
/// outlives the box it belonged to is residue — unbounded growth over a boot's worth of sessions, and a
/// live mapping to a physical frame the frame allocator has been told nothing about.
///
/// # Why a token rather than a `close` that reaches into the kernel
///
/// `synthyrion_sandbox` does not depend on `microkernel` and must not — the sandbox manager is *below* the
/// kernel's syscall surface, and an edge that way would invert the layering (and cycle, since
/// `microkernel` already depends on `synthyrion_sandbox`). So disposal is minted here and **presented** to
/// [`microkernel::Kernel::dispose`], the same direction [`Placement`] already travels.
///
/// The token carries the root for the same reason `Placement` does: a bare "some box died" would let a
/// caller collect the wrong tree. Because it can only be minted by a box that is *already* scrubbed,
/// "collect the address space of a box that is still running" is not a branch the kernel has to refuse
/// at runtime — it is an argument that cannot be constructed.
pub struct Disposal {
    root: u64,
    box_id: BoxId,
}

impl Disposal {
    /// The address-space root that must be collected — the tree the dead box was running under.
    pub fn aspace_root(&self) -> u64 {
        self.root
    }
    /// Which box was torn down.
    pub fn box_id(&self) -> BoxId {
        self.box_id
    }
}

/// Manages the session-box tree: hands out distinct address-space roots and confined subtrees, and owns the
/// confinement map so cross-box reachability can be answered authoritatively.
pub struct Sandboxer {
    confine: Confinement,
    ns_alloc: NsAllocator,
    fs_root: DirId,
    next_box: u32,
    next_root: u64,
    next_dir: u64,
    /// Every grant this manager has issued, in issue order. [`Confinement`] can answer "may a reach b"
    /// but cannot enumerate its own grants, so teardown would have no way to withdraw the ones naming a
    /// closing box — and a reused directory id would inherit its reach.
    issued: Vec<(DirId, DirId)>,
}

impl Sandboxer {
    /// Create the manager. `fs_root` is the top of the confined directory world; every box gets a fresh
    /// subtree directly beneath it (so sibling boxes are mutually unreachable by default).
    pub fn new(fs_root: DirId) -> Self {
        let mut confine = Confinement::new();
        confine.add_root(fs_root);
        Sandboxer {
            confine,
            ns_alloc: NsAllocator::new(),
            fs_root,
            next_box: 1,
            next_root: 0x1_0000, // page-aligned distinct roots
            next_dir: fs_root.0 + 1,
            issued: Vec::new(),
        }
    }

    fn fresh_box(&mut self) -> BoxId {
        let id = BoxId(self.next_box);
        self.next_box += 1;
        id
    }
    fn fresh_root(&mut self) -> u64 {
        let r = self.next_root;
        self.next_root += 0x1000;
        r
    }
    fn fresh_dir_under(&mut self, parent: DirId) -> DirId {
        let d = DirId(self.next_dir);
        self.next_dir += 1;
        self.confine.add_dir(d, parent);
        d
    }

    /// Open a top-level session (e.g. the browser) in its own box: permission subset of the OS, its own
    /// address space, its own confined subtree beneath the FS root, and a cgroup.
    pub fn open_session(&mut self, os_rights: &[Permission], requested: &[Permission], cap: ResourceCap) -> SessionBox {
        let id = self.fresh_box();
        // Permissions: start from the OS's rights and keep only what is both held and requested.
        let os = Sandbox::root("os", os_rights.to_vec());
        let sandbox = os.spawn_child("session", requested);
        let root = self.fresh_root();
        let home = self.fresh_dir_under(self.fs_root);
        SessionBox {
            id,
            parent: None,
            sandbox,
            aspace: AddressSpace::new(root),
            home,
            ns: NamespaceSet::root(),
            cgroup: Cgroup::new(cap),
            sensitive: false,
            scrubbed: false,
        }
    }

    /// Open a **sensitive sub-sandbox** (bank / purchase) beneath `parent`: a strict permission subset, a
    /// fresh address space (memory isolation), a distinct confined subtree unreachable from the parent (HDD
    /// isolation), an unshared mount namespace, and its own tighter cgroup.
    pub fn open_sensitive(&mut self, parent: &SessionBox, requested: &[Permission], cap: ResourceCap) -> SessionBox {
        let id = self.fresh_box();
        let sandbox = parent.sandbox.spawn_child("sensitive", requested); // intersection: never more than parent
        let root = self.fresh_root();
        // A sibling subtree under the FS root — NOT under the parent's home — so neither can reach the other.
        let home = self.fresh_dir_under(self.fs_root);
        let mut ns = *parent.namespaces();
        self.ns_alloc.unshare_mount(&mut ns); // its own view of the filesystem mounts
        self.ns_alloc.unshare_pid(&mut ns); // ...and its own process view: no ptrace/signal reach into it
        SessionBox {
            id,
            parent: Some(parent.id),
            sandbox,
            aspace: AddressSpace::new(root),
            home,
            ns,
            cgroup: Cgroup::new(cap),
            sensitive: true,
            scrubbed: false,
        }
    }

    /// Can a subject in box `a` reach box `b`'s directory subtree? False for sibling boxes with no grant —
    /// the concrete statement of HDD isolation between sessions.
    pub fn can_reach(&self, a: &SessionBox, b: &SessionBox) -> bool {
        self.confine.may(a.home, b.home)
    }

    /// Explicitly grant `a` access into `b`'s subtree (added security for a deliberate cross-box share).
    pub fn grant_reach(&mut self, a: &SessionBox, b: &SessionBox) {
        self.confine.grant(a.home, b.home);
        if !self.issued.contains(&(a.home, b.home)) {
            self.issued.push((a.home, b.home));
        }
    }

    /// Tear a box down. Not a flag — an actual teardown, in three parts, because "scrubbed" is a claim
    /// `synthyrion_policy` publishes (`SandboxRamScrub`: *"a closed session's memory is released without being
    /// scrubbed"* is its stated failure) and a claim nothing enforces is not a control:
    ///
    ///   1. **RAM** — the box's address space is replaced by an empty one at the same root, so every
    ///      mapping it held stops translating. The physical wipe is the kernel's; what this layer owes is
    ///      that no *reference* to a sensitive frame outlives the session.
    ///   2. **Authority** — the box surrenders every permission, so a stale handle cannot act.
    ///   3. **Reach** — every grant naming this box, in either direction, is revoked, so a directory id
    ///      recycled for a later box cannot inherit the closed box's reach.
    ///
    /// One-shot: returns `true` the first time and `false` afterwards, and it is strictly local — no other
    /// box's mappings, permissions or reachability change. Read the state back with
    /// [`SessionBox::is_scrubbed`].
    pub fn close(&mut self, session: &mut SessionBox) -> bool {
        if session.scrubbed {
            return false;
        }
        // 1. Drop every mapping. Same root, so the box's identity (and its distinctness from every other
        //    box's root) survives teardown — reusing a root would be its own isolation bug.
        session.aspace = AddressSpace::new(session.aspace.root());
        // 2. Surrender every right.
        session.sandbox = Sandbox::root("scrubbed", Vec::new());
        // 3. Withdraw every grant naming this box, in either direction.
        let home = session.home;
        self.issued.retain(|&(a, b)| {
            if a == home || b == home {
                self.confine.revoke(a, b);
                false
            } else {
                true
            }
        });
        session.scrubbed = true;
        true
    }
}

// ═══════════════════════════════════════════ the kernel's place / dispose calls, for a caller that holds a live box (B0-2) ═══════════════════════════════════════════

/// **`place` and `dispose`, now OUTSIDE the kernel.** `microkernel::Kernel` no longer depends on this crate (B0-2, lane SEL4-EQUIV, 2026-10-20: the kernel's
/// closure shrinks by the sandbox controller). It asks for the sandbox-controller CAPABILITY instead (`Kernel::place_authorized`, `dispose_authorized`). This
/// trait keeps the old calls for a caller that holds a [`Placement`] or a [`Disposal`]: those tokens are still what a caller cannot conjure (private fields,
/// minted only from a live box), and the trait turns them into the address-space root the kernel now takes. Import the trait to use the methods.
pub trait KernelPlace {
    /// Bind a parked confined task to the live box the placement names. `false` for an unknown task or one not awaiting placement.
    fn place(&mut self, id: u64, placement: &Placement) -> bool;
    /// Tear down a dead box: reap its tasks, prune its shares, collect its address-space tree. `true` when a tree was collected.
    fn dispose(&mut self, disposal: &Disposal) -> bool;
}

impl KernelPlace for microkernel::Kernel {
    fn place(&mut self, id: u64, placement: &Placement) -> bool {
        let auth = self.sealed_sandbox_cap(synthyrion_caps::Rights::WRITE);
        // A capability this kernel has just minted always verifies; `Err` is unreachable.
        self.place_authorized(&auth, id, placement.aspace_root()).unwrap_or(false)
    }

    fn dispose(&mut self, disposal: &Disposal) -> bool {
        let auth = self.sealed_sandbox_cap(synthyrion_caps::Rights::WRITE);
        self.dispose_authorized(&auth, disposal.aspace_root()).unwrap_or(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use synthyrion_vmm::{PRESENT, WRITABLE};

    fn cap(mem: u64) -> ResourceCap {
        ResourceCap { mem_bytes: mem, cpu_shares: 100, io_bps: 1 << 20 }
    }

    fn os_rights() -> Vec<Permission> {
        alloc::vec![Permission::Storage, Permission::Cookies, Permission::Host("*".into()), Permission::Downloads]
    }

    #[test]
    fn a_browser_session_gets_its_own_box_with_a_permission_subset() {
        let mut sb = Sandboxer::new(DirId(1));
        let browser = sb.open_session(
            &os_rights(),
            &[Permission::Storage, Permission::Cookies, Permission::Host("*".into())],
            cap(64 << 20),
        );
        assert!(browser.may(&Permission::Cookies));
        assert!(!browser.may(&Permission::Downloads), "not requested -> not held, even though the OS has it");
        assert!(browser.parent().is_none());
        assert_ne!(browser.aspace_root(), 0, "has its own address space");
    }

    #[test]
    fn a_banking_sub_sandbox_is_memory_isolated_from_the_browser() {
        let mut sb = Sandboxer::new(DirId(1));
        let mut browser = sb.open_session(&os_rights(), &[Permission::Cookies, Permission::Host("*".into())], cap(64 << 20));
        let mut bank = sb.open_sensitive(&browser, &[Permission::Cookies, Permission::Host("bank.example".into())], cap(8 << 20));

        // Distinct address-space roots.
        assert_ne!(bank.aspace_root(), browser.aspace_root());

        // The bank maps a secret page in ITS address space...
        let secret_va: u64 = 0x0000_0000_0040_0000;
        bank.address_space().map(secret_va, 0x00AA_0000, PRESENT | WRITABLE).ok();
        assert!(bank.address_space().translate(secret_va).is_some(), "mapped in the bank box");
        // ...and it is simply unaddressable from the browser's address space.
        assert!(browser.address_space().translate(secret_va).is_none(), "the browser cannot address the bank's RAM");
    }

    #[test]
    fn a_banking_sub_sandbox_is_hdd_isolated_and_mount_unshared() {
        let mut sb = Sandboxer::new(DirId(1));
        let browser = sb.open_session(&os_rights(), &[Permission::Cookies], cap(64 << 20));
        let bank = sb.open_sensitive(&browser, &[Permission::Cookies], cap(8 << 20));

        // Neither can reach the other's files.
        assert!(!sb.can_reach(&browser, &bank), "browser cannot read the bank box's files");
        assert!(!sb.can_reach(&bank, &browser), "bank box cannot read the browser's files");
        // Its filesystem view is its own.
        assert!(!bank.namespaces().shares_mount(browser.namespaces()), "unshared mount namespace");
        assert!(bank.is_sensitive());
    }

    #[test]
    fn a_sub_sandbox_can_never_exceed_its_parents_permissions() {
        let mut sb = Sandboxer::new(DirId(1));
        let browser = sb.open_session(&os_rights(), &[Permission::Cookies], cap(64 << 20));
        // The bank asks for Downloads too, but the browser box never held it -> intersection denies it.
        let bank = sb.open_sensitive(&browser, &[Permission::Cookies, Permission::Downloads], cap(8 << 20));
        assert!(bank.may(&Permission::Cookies));
        assert!(!bank.may(&Permission::Downloads), "cannot gain a right the parent lacks");
    }

    #[test]
    fn a_live_box_mints_a_placement_and_a_scrubbed_box_cannot() {
        // G-B: the placement token is how `requires_sandbox` becomes load-bearing. Two properties:
        // the token names the BOX's address space (not a caller-chosen one), and a disposed box
        // refuses to host — R-3 enforced, not asserted.
        let mut sb = Sandboxer::new(DirId(1));
        let mut s = sb.open_session(&os_rights(), &[Permission::Storage], cap(32 << 20));
        let p = s.placement().expect("a live box hosts");
        assert_eq!(p.aspace_root(), s.aspace_root(), "the placement IS the box's address space");
        assert_eq!(p.box_id(), s.id());
        assert!(sb.close(&mut s), "teardown");
        assert!(s.placement().is_none(), "a scrubbed box must refuse to mint a placement");
    }

    #[test]
    fn an_explicit_grant_opens_a_cross_box_share_and_close_scrubs() {
        let mut sb = Sandboxer::new(DirId(1));
        let a = sb.open_session(&os_rights(), &[Permission::Storage], cap(32 << 20));
        let b = sb.open_session(&os_rights(), &[Permission::Storage], cap(32 << 20));
        assert!(!sb.can_reach(&a, &b));
        sb.grant_reach(&a, &b);
        assert!(sb.can_reach(&a, &b), "deliberate share after an explicit grant");

        let mut bank = sb.open_sensitive(&a, &[Permission::Storage], cap(8 << 20));
        assert!(sb.close(&mut bank), "first close scrubs the box's RAM");
        assert!(!sb.close(&mut bank), "already scrubbed");
    }
}
