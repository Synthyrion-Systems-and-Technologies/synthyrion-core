// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Nested capability sandbox for browser extensions (formerly the standalone `synthyrion_ext_sandbox`
//! crate; merged into `synthyrion_sandbox` 2026-09-24, owner ruling K17 / #25).
//!
//! A browser extension (Chrome/Edge/WebExtension) is untrusted code with a huge attack surface. SYNTHYRION
//! runs each extension in a **child sandbox of the browser** — the browser is the *parent* sandbox, the
//! extension a further-restricted *child*. The child holds only the **intersection** of what its manifest
//! requests and what the parent already holds: a strict subset, **never more**. Every extension API call
//! (`chrome.*`/`browser.*`) is **mediated** by the parent and checked against the child's grants — the
//! extension gets no direct access to anything.
//!
//! Defense in depth: **extension ⊂ browser ⊂ OS**. A compromised extension is confined to its granted
//! capabilities; even a child-sandbox escape lands inside the browser's sandbox; even that lands in
//! ring-3 under the OS capability model. This mirrors [`synthyrion_ai_gate::topology`]'s rule — a child can
//! never obtain authority the parent didn't hand it.
//!
//! This module is the deterministic capability model. The runtime isolation (a WASM/ring-3 sub-process
//! per extension) and the `chrome.*` API compatibility shim are the browser's job; this decides *what a
//! sandbox may do*. Part of `synthyrion_sandbox`'s `no_std` + `alloc`, no-unsafe crate.
//!
//! # G3 status (2026-08-05) — the runtime half now has its first enforcing consumer
//!
//! For the period measured by `SYNTHYRION_SANDBOX_EXECUTION_STANDARD.md` §4.1 this model was POLICY ONLY:
//! nothing at runtime consulted it, so an extension was confined by intention. The browser layer now
//! does the job this header assigns it: `synthyrion_web::run_extension` runs an extension's content script
//! in its **own interpreter**, under a **live `synthyrion_sandbox::SessionBox` placement token** (demanded
//! in the signature — unconfined extension interpretation is unrepresentable there), and exposes the
//! page DOM **only if [`mediate`] authorizes `ActiveTab`/`AllTabs`** for the child sandbox. Still open,
//! sized in the standard's implementation record: the `chrome.*` API shim over [`mediate`] for the
//! remaining [`Permission`] variants, and per-extension process/WASM isolation below the interpreter.

use alloc::string::{String, ToString};
use alloc::vec::Vec;

/// A capability an extension can hold — the WebExtension permissions, as least-privilege grants.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Permission {
    /// Persistent extension storage.
    Storage,
    /// Read/act on the currently-focused tab only.
    ActiveTab,
    /// Read/act on all tabs.
    AllTabs,
    /// Read/write cookies.
    Cookies,
    /// Network access to hosts matching a pattern (e.g. `"*.example.com"` or `"https://api.site/*"`).
    Host(String),
    /// Manage downloads.
    Downloads,
    /// Show notifications.
    Notifications,
    /// Read the clipboard.
    ClipboardRead,
}

impl Permission {
    /// Does `self` (a granted permission) authorize `req` (a requested one)? Exact for most; a granted
    /// `Host` pattern authorizes a requested host that matches it (simple `*` glob).
    ///
    /// `req` is a **concrete host** here — one URL an extension is trying to reach. Use
    /// [`Permission::subsumes`] when `req` is itself a pattern being handed to a child sandbox; the
    /// two are different questions and conflating them widens authority (see `subsumes`).
    fn authorizes(&self, req: &Permission) -> bool {
        match (self, req) {
            (Permission::Host(pat), Permission::Host(host)) => host_matches(pat, host),
            _ => self == req,
        }
    }

    /// Does holding `self` authorize handing out `req` **as a standing grant**?
    ///
    /// For everything except `Host` this is [`authorizes`](Self::authorizes). For `Host` it is
    /// strictly stronger, and the difference is a real escalation the earlier code permitted.
    ///
    /// `spawn_child` used to ask `authorizes`: "does the parent's pattern match this string, read as a
    /// host?" — and then store that string as the child's *pattern*. Those are not the same question.
    /// A string can match a pattern while denoting a *broader* pattern than the one that matched it.
    /// Measured, before this fix:
    ///
    /// ```text
    /// parent grant "**"   (matches only hosts that literally end in '*' — nothing on the internet)
    /// child requests "*"  ("*" ends with "*", so the parent's pattern matched it)
    /// child now holds "*" -> evil.com, a.example.com, ANY host. The parent could reach none of them.
    /// ```
    ///
    /// The general shape: with `pat = pre * suf`, widening is possible exactly when `suf` itself
    /// contains a `*`, because only then can the child's own `*` land inside the region the parent's
    /// suffix was checking. `"a*b*c"` grants `"ab*c"`, which reaches `abXc` — a host `"a*b*c"` cannot.
    ///
    /// So containment is decided on the **languages**, not on the text: `pre_c` must start with
    /// `pre_p` and `suf_c` must end with `suf_p`, which is exactly "every host the child can name, the
    /// parent could already have named".
    fn subsumes(&self, req: &Permission) -> bool {
        match (self, req) {
            (Permission::Host(pat), Permission::Host(child)) => pattern_subsumes(pat, child),
            _ => self == req,
        }
    }
}

/// A capability sandbox: an id and the exact set of permissions it holds.
#[derive(Clone, Debug)]
pub struct Sandbox {
    id: String,
    granted: Vec<Permission>,
}

impl Sandbox {
    /// The root (browser) sandbox holding a set of capabilities.
    pub fn root(id: &str, granted: Vec<Permission>) -> Self {
        Sandbox { id: id.to_string(), granted }
    }

    pub fn id(&self) -> &str {
        &self.id
    }

    pub fn granted(&self) -> &[Permission] {
        &self.granted
    }

    /// Does this sandbox hold a capability authorizing `req`? Checked on every mediated API call.
    pub fn may(&self, req: &Permission) -> bool {
        self.granted.iter().any(|g| g.authorizes(req))
    }

    /// Spawn a **child** sandbox (an extension) that requests `requested`. It receives only the
    /// permissions this parent already authorizes — the intersection — so it can NEVER hold more
    /// authority than its parent. A permission the parent lacks is silently dropped (least privilege).
    /// Whether this sandbox may hand `req` to a child **as a grant**. Stronger than [`may`](Self::may)
    /// for `Host` patterns; see [`Permission::subsumes`].
    pub fn may_delegate(&self, req: &Permission) -> bool {
        self.granted.iter().any(|g| g.subsumes(req))
    }

    // synthyrion-mediation: argued -- NAME MATCH ONLY -- no code begins executing here. What this spawns is a Sandbox, which is a permission SET, not a task: it allocates no stack, takes no entry point, and touches no scheduler. It computes the intersection of the parent's grants with the child's request, so its output holds strictly LESS authority than its input and it cannot be the step at which privilege is acquired
    pub fn spawn_child(&self, child_id: &str, requested: &[Permission]) -> Sandbox {
        let mut granted = Vec::new();
        for r in requested {
            // `may_delegate`, not `may`: what is being handed over is a standing pattern, not one
            // host lookup. Asking `may` here let a child name hosts its parent never could.
            if self.may_delegate(r) && !granted.iter().any(|g: &Permission| g == r) {
                granted.push(r.clone());
            }
        }
        Sandbox { id: child_id.to_string(), granted }
    }
}

/// The parent mediates an extension's API request: allowed only if the child sandbox holds the
/// capability. This is the single choke point every `chrome.*` call passes through.
pub fn mediate(child: &Sandbox, request: &Permission) -> bool {
    child.may(request)
}

/// Simple host-pattern match: the FIRST `*` matches any run of characters; any later `*` is a literal.
/// `pat` is the granted pattern, `host` a concrete host.
///
/// Deliberately narrower than Chrome's documented match patterns in one respect: Chrome's
/// `*.example.com` also matches the bare `example.com`, this does not (the leading `.` is required).
/// That deviation is left in place on purpose — it only ever *withholds* authority, and widening to
/// match the standard would grant every sandbox in the tree access to a registrable domain it was
/// never audited for. A grant that needs the apex must name it.
fn host_matches(pat: &str, host: &str) -> bool {
    match pat.split_once('*') {
        None => pat == host,
        Some((pre, suf)) => host.len() >= pre.len() + suf.len() && host.starts_with(pre) && host.ends_with(suf),
    }
}

/// Is every host `child` can name also nameable by `parent`? Language containment, not text matching.
///
/// With `x = pre_x * suf_x` (first `*`), `host_matches(x, h)` holds exactly for the hosts that begin
/// with `pre_x` and end with `suf_x`. Containment of those two sets is therefore decided by the two
/// affixes, and the witness for the "only if" direction is a host whose middle is a long run of a
/// character appearing in neither suffix.
fn pattern_subsumes(parent: &str, child: &str) -> bool {
    match (parent.split_once('*'), child.split_once('*')) {
        // Neither is a pattern: one host authorizes exactly itself.
        (None, None) => parent == child,
        // An exact grant can never authorize a pattern — a pattern names more than one host, and the
        // grant names one.
        (None, Some(_)) => false,
        // The child names a single host; the ordinary match decides it.
        (Some(_), None) => host_matches(parent, child),
        (Some((pp, ps)), Some((cp, cs))) => cp.starts_with(pp) && cs.ends_with(ps),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn browser() -> Sandbox {
        Sandbox::root(
            "browser",
            vec![
                Permission::Storage,
                Permission::ActiveTab,
                Permission::Cookies,
                Permission::Host("*.example.com".to_string()),
            ],
        )
    }

    #[test]
    fn a_child_gets_only_the_intersection_never_more() {
        let ext = browser().spawn_child(
            "ext-1",
            &[
                Permission::Storage,          // parent has it -> granted
                Permission::ActiveTab,        // parent has it -> granted
                Permission::AllTabs,          // parent does NOT -> dropped
                Permission::Downloads,        // parent does NOT -> dropped
            ],
        );
        assert!(ext.may(&Permission::Storage));
        assert!(ext.may(&Permission::ActiveTab));
        assert!(!ext.may(&Permission::AllTabs)); // cannot escalate beyond the parent
        assert!(!ext.may(&Permission::Downloads));
        assert_eq!(ext.granted().len(), 2);
    }

    #[test]
    fn every_api_call_is_mediated_against_the_childs_grants() {
        let ext = browser().spawn_child("ext-2", &[Permission::Storage]);
        assert!(mediate(&ext, &Permission::Storage)); // granted -> allowed
        assert!(!mediate(&ext, &Permission::Cookies)); // not granted -> denied
        assert!(!mediate(&ext, &Permission::AllTabs)); // never had it -> denied
    }

    #[test]
    fn host_permissions_match_by_pattern_within_the_parents_grant() {
        let ext = browser().spawn_child(
            "ext-3",
            &[Permission::Host("*.example.com".to_string())],
        );
        assert!(ext.may(&Permission::Host("api.example.com".to_string())));
        assert!(ext.may(&Permission::Host("cdn.example.com".to_string())));
        assert!(!ext.may(&Permission::Host("evil.com".to_string()))); // outside the pattern
        // and a child cannot widen the host grant beyond the parent's pattern
        let narrower = browser().spawn_child("ext-4", &[Permission::Host("evil.com".to_string())]);
        assert!(!narrower.may(&Permission::Host("evil.com".to_string()))); // parent never authorized it
    }

    #[test]
    fn nesting_further_restricts_never_widens() {
        // extension spawns its own sub-context (e.g. a content script) -> can only lose authority
        let ext = browser().spawn_child("ext-5", &[Permission::Storage, Permission::ActiveTab]);
        let sub = ext.spawn_child("content-script", &[Permission::Storage, Permission::Cookies]);
        assert!(sub.may(&Permission::Storage)); // ext had it
        assert!(!sub.may(&Permission::Cookies)); // ext did NOT -> the sub can't gain it
        assert!(!sub.may(&Permission::ActiveTab)); // sub didn't request it
    }
}
