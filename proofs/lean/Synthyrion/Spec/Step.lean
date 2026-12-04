-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Basic
/-!
# Synthyrion Core abstract specification: transitions (A1)

`Step e s s'` is the kernel transition relation. User operations are performed by the current
thread `t` and only through capabilities in `t`'s own CNode. Kernel events (`sched`, `irq`) have no
actor. Preconditions are part of the relation; a failing precondition has no transition (the
implementation returns an error and leaves the state unchanged: a no-op that needs no case).
-/
namespace Synthyrion.Spec
open Classical

/-- Update thread `x` with `f` (existence is preserved). -/
def KState.setThread (s : KState) (x : Nat) (f : Thread → Thread) : KState :=
  { s with threads := fun y => if y = x then (s.threads y).map f else s.threads y }

/-- Signal notification `n`: wake its first waiter, else latch the word. Total; no-op if `n` is no notification. -/
def KState.doSignal (s : KState) (n : Nat) : KState :=
  match s.ipc n with
  | some (.ntfn _ []) => { s with ipc := upd s.ipc n (some (.ntfn 1 [])) }
  | some (.ntfn w (r :: rs)) =>
      { (s.setThread r (fun th => { th with st := .ready, msg := 1 })) with
        ipc := upd s.ipc n (some (.ntfn w rs)) }
  | _ => s

def tierRank : Tier → Nat | .rt => 2 | .strict => 1 | .stride => 0

/-- `u` may be chosen over `v`: rt over strict over stride; strict by priority; stride by pass. -/
def Thread.dominates (u v : Thread) : Prop :=
  tierRank v.tier < tierRank u.tier ∨
  (u.tier = v.tier ∧ (u.tier = .strict → v.prio ≤ u.prio) ∧ (u.tier = .stride → u.pass ≤ v.pass))

/-- Preempt the current thread (it becomes ready), leaving no current thread. -/
def KState.preempt (s : KState) : KState :=
  match s.cur with
  | some c => { s.setThread c (fun th => { th with st := .ready }) with cur := none }
  | none => s

/-- The kernel's inbox bound (`INBOX_CAP`, `lib.rs:52`) and the per-sender in-flight bound (`MAX_OUTSTANDING_SENDS`, `lib.rs:55`). -/
def inboxCap : Nat := 32
def maxOutstanding : Nat := 32

inductive Op
  | mint (a b : Nat) (mask : Rights)
  | delete (a : Nat)
  | revoke (a : Nat)
  | grant (a k d : Nat) (mask : Rights)
  | write (a v : Nat)
  | send (a v : Nat)
  | recv (a : Nat)
  | signal (a : Nat)
  | wait (a : Nat)
  | setPrio (ka k p : Nat)
  | setMaxPrio (ka k m : Nat)
  | map (k f vaddr : Nat) (r : Rights)
  | fault (f : Fault)
  | faultReply (k : Nat)

inductive Event
  | user (t : Nat) (op : Op)
  | sched
  | domTick
  | irq (n : Nat)

inductive Step : Event → KState → KState → Prop
  /-- Derive a (possibly weaker) capability into an empty slot of the caller's own CNode. -/
  | mint {s t a b mask c} :
      s.cur = some t → s.slots (t, a) = some c → s.slots (t, b) = none →
      Step (.user t (.mint a b mask)) s
        { s with slots := upd s.slots (t, b) (some (c.attenuate mask)),
                 parent := upd s.parent (t, b) (some (t, a)) }
  /-- Delete a slot; its children are re-parented to its parent. -/
  | delete {s t a c} :
      s.cur = some t → s.slots (t, a) = some c →
      Step (.user t (.delete a)) s
        { s with slots := upd s.slots (t, a) none,
                 parent := fun x => if x = (t, a) then none
                   else if s.parent x = some (t, a) then s.parent (t, a) else s.parent x }
  /-- Selective revoke: delete every strict descendant of the slot. -/
  | revoke {s t a c} :
      s.cur = some t → s.slots (t, a) = some c →
      Step (.user t (.revoke a)) s
        { s with slots := fun x => if Desc s.parent x (t, a) then none else s.slots x,
                 parent := fun x => if Desc s.parent x (t, a) then none else s.parent x }
  /-- Pass an attenuated copy of a GRANT-able capability into another thread's CNode, through a
      GRANT-able Task capability naming that thread. -/
  | grant {s t a k d mask c ct} :
      s.cur = some t → s.slots (t, a) = some c → c.rights.has R_GRANT →
      s.slots (t, k) = some ct → ct.kind = .task → ct.rights.has R_GRANT →
      s.slots (ct.obj, d) = none →
      Step (.user t (.grant a k d mask)) s
        { s with slots := upd s.slots (ct.obj, d) (some (c.attenuate mask)),
                 parent := upd s.parent (ct.obj, d) (some (t, a)) }
  /-- Mutate a memory / device / vault object, needing the write right. -/
  | write {s t a v c} :
      s.cur = some t → s.slots (t, a) = some c →
      (c.kind = .memory ∨ c.kind = .device ∨ c.kind = .vault) →
      c.rights.has (writeRight c.kind) → s.objExists c.kind c.obj →
      Step (.user t (.write a v)) s
        { s with data := fun k o => if k = c.kind ∧ o = c.obj then some v else s.data k o }
  /-- **SEND** (kernel `send` / `send_caps`, `lib.rs:1252`, `ipcx.rs:780`): NEVER blocks. The endpoint capability (WRITE) NAMES a task; the word is
      appended to that task's inbox, refused (no transition) when the inbox is full or the sender already has `maxOutstanding` messages in
      flight. The kernel's synchronous-endpoint twin of seL4 is not what the kernel does (row F13b). SPEC-FOLLOWS-KERNEL-1 (9). -/
  | send {s t a v c tr} :
      s.cur = some t → s.slots (t, a) = some c → c.kind = .endpoint → c.rights.has R_WRITE →
      s.threads c.obj = some tr → (s.inbox c.obj).length < inboxCap → s.outstanding t < maxOutstanding →
      Step (.user t (.send a v)) s
        { s with inbox := upd s.inbox c.obj (s.inbox c.obj ++ [(t, v)]),
                 outstanding := upd s.outstanding t (s.outstanding t + 1) }
  /-- **RECV** (kernel `Recv` / `receive`, `lib.rs:1259`, `ipcx.rs:1078`): NEVER blocks, and only on one's OWN endpoint (the capability names the
      caller). With a queued message the oldest is taken, its word lands in the caller's message register and the sender's in-flight count drops;
      with none the kernel answers `WouldBlock` / `Empty` and changes nothing (no transition here). -/
  | recv {s t a c f v rest} :
      s.cur = some t → s.slots (t, a) = some c → c.kind = .endpoint → c.rights.has R_READ → c.obj = t →
      s.inbox t = (f, v) :: rest →
      Step (.user t (.recv a)) s
        { s.setThread t (fun th => { th with msg := v }) with
          inbox := upd s.inbox t rest, outstanding := upd s.outstanding f (s.outstanding f - 1) }
  | signal {s t a c} :
      s.cur = some t → s.slots (t, a) = some c → c.kind = .notification → c.rights.has R_WRITE →
      Step (.user t (.signal a)) s (s.doSignal c.obj)
  | waitLatched {s t a c w} :
      s.cur = some t → s.slots (t, a) = some c → c.kind = .notification → c.rights.has R_READ →
      s.ipc c.obj = some (.ntfn w []) → w ≠ 0 →
      Step (.user t (.wait a)) s
        { s.setThread t (fun th => { th with msg := w }) with
          ipc := upd s.ipc c.obj (some (.ntfn 0 [])) }
  | waitBlock {s t a c ws} :
      s.cur = some t → s.slots (t, a) = some c → c.kind = .notification → c.rights.has R_READ →
      s.ipc c.obj = some (.ntfn 0 ws) →
      (∀ x ∈ ws, ∃ th, s.threads x = some th ∧ th.st = .blockedNtfn c.obj) →
      Step (.user t (.wait a)) s
        { s.setThread t (fun th => { th with st := .blockedNtfn c.obj }) with
          ipc := upd s.ipc c.obj (some (.ntfn 0 (ws ++ [t]))), cur := none }
  /-- Set a thread's strict priority. The kernel (`mcp_gate`, `objects.rs`) needs TWO Task capabilities with WRITE: the caller's OWN (`ca`, naming
      the caller, so a task cannot borrow another task's authority) and the target's (`c`); the priority is bounded by the CALLER'S max controlled
      priority only (the target's own is not consulted). SPEC-FOLLOWS-KERNEL-1 (3). -/
  | setPrio {s t ka k p ca c th tt} :
      s.cur = some t → s.slots (t, ka) = some ca → ca.kind = .task → ca.rights.has R_WRITE → ca.obj = t →
      s.slots (t, k) = some c → c.kind = .task → c.rights.has R_WRITE →
      s.threads t = some th → s.threads c.obj = some tt → p ≤ th.maxPrio →
      Step (.user t (.setPrio ka k p)) s (s.setThread c.obj (fun x => { x with prio := p }))
  /-- Set another thread's maximum controlled priority, never above the caller's own. The target's CURRENT priority is NOT clamped
      (the kernel `set_task_mcp`, `objects.rs`, does not clamp it; seL4 `TCB_SetMCPriority` neither): a lowered MCP bounds what the target can
      SET afterwards, not what it already runs at (SPEC-FOLLOWS-KERNEL-1, divergence 2). -/
  | setMaxPrio {s t ka k m ca c th} :
      s.cur = some t → s.slots (t, ka) = some ca → ca.kind = .task → ca.rights.has R_WRITE → ca.obj = t →
      s.slots (t, k) = some c → c.kind = .task → c.rights.has R_WRITE →
      s.threads t = some th → m ≤ th.maxPrio →
      Step (.user t (.setMaxPrio ka k m)) s
        (s.setThread c.obj (fun x => { x with maxPrio := m }))
  /-- Map a frame into a thread's address space; never writable and executable at once (W^X); an already mapped page is REFUSED
      (`check_free_range`, `microkernel/src/space.rs:487`: Denied; the object path answers `MapError::Occupied`), never silently replaced (corrected 2026-11-04, PROOF-MEM-HW). -/
  | map {s t k f vaddr r ct cf tt asp} :
      s.cur = some t → s.slots (t, k) = some ct → ct.kind = .task → ct.rights.has R_MAP →
      s.slots (t, f) = some cf → cf.kind = .memory → cf.rights.has R_MAP →
      r.sub cf.rights → ¬ (r.has R_WRITE ∧ r.has R_EXECUTE) →
      s.threads ct.obj = some tt → s.aspaces tt.aspace = some asp → asp vaddr = none →
      Step (.user t (.map k f vaddr r)) s
        { s with aspaces := upd s.aspaces tt.aspace (some (upd asp vaddr (some (cf.obj, r)))) }
  | fault {s t fl} :
      s.cur = some t →
      Step (.user t (.fault fl)) s
        { s.setThread t (fun th => { th with st := .faulted fl }) with cur := none }
  | faultReply {s t k c tt fl} :
      s.cur = some t → s.slots (t, k) = some c → c.kind = .task → c.rights.has R_WRITE →
      s.threads c.obj = some tt → tt.st = .faulted fl →
      Step (.user t (.faultReply k)) s (s.setThread c.obj (fun x => { x with st := .ready }))
  /-- Pick the best ready thread. -/
  | schedule {s u tu} :
      s.preempt.threads u = some tu → tu.st = .ready → tu.dom = s.curDom →
      (∀ v tv, s.preempt.threads v = some tv → tv.st = .ready → tv.dom = s.curDom →
        tu.dominates tv) →
      Step .sched s { s.preempt.setThread u (fun x => { x with st := .running }) with cur := some u }
  | idle {s} :
      (∀ v tv, s.preempt.threads v = some tv → tv.dom = s.curDom → tv.st ≠ .ready) →
      Step .sched s s.preempt
  /-- The static domain switch: the running thread is preempted and the next domain's slice starts. -/
  | domTick {s} :
      Step .domTick s { s.preempt with curDom := s.domNext s.curDom }
  /-- IRQ delivery: signal the notification bound to the line. -/
  | irq {s n b} :
      s.irqBind n = some b → Step (.irq n) s (s.doSignal b)

/-- **map_refuses_mapped_page.** `Step.map` has a transition only onto an UNMAPPED page: the kernel refuses an overlap
(`check_free_range`, `space.rs:487`), it never replaces a mapping. (PROOF-MEM-HW, 2026-11-04; the earlier relation allowed the
replacement. A relation that allows it again makes this theorem fail: plant ST1.) -/
theorem map_refuses_mapped_page {s s' : KState} {t k f vaddr : Nat} {r : Rights}
    (h : Step (.user t (.map k f vaddr r)) s s') :
    ∃ ct tt asp, s.slots (t, k) = some ct ∧ s.threads ct.obj = some tt ∧ s.aspaces tt.aspace = some asp ∧
      asp vaddr = none := by
  cases h with
  | map _ hct _ _ _ _ _ _ _ htt hasp hnone => exact ⟨_, _, _, hct, htt, hasp, hnone⟩

/-- **setMaxPrio_keeps_prio.** Lowering a thread's maximum controlled priority never changes any thread's current priority (the
kernel does not clamp it). Plant ST3 restores the clamp. -/
theorem setMaxPrio_keeps_prio {s s' : KState} {t ka k m : Nat} (h : Step (.user t (.setMaxPrio ka k m)) s s') (y : Nat) :
    (s'.threads y).map (·.prio) = (s.threads y).map (·.prio) := by
  cases h with
  | setMaxPrio =>
      simp only [KState.setThread]
      split <;> simp_all [Option.map_map, Function.comp_def]

/-- **setPrio_needs_own_task_cap.** A priority change is made through the caller's OWN Task capability with WRITE (one naming the
caller), in addition to the target's. Plant ST4 drops the "names the caller" premise. -/
theorem setPrio_needs_own_task_cap {s s' : KState} {t ka k p : Nat} (h : Step (.user t (.setPrio ka k p)) s s') :
    ∃ ca, s.slots (t, ka) = some ca ∧ ca.kind = .task ∧ ca.rights.has R_WRITE ∧ ca.obj = t := by
  cases h with
  | setPrio hcur hca hcak hcaw hcao => exact ⟨_, hca, hcak, hcaw, hcao⟩

/-- **setMaxPrio_needs_own_task_cap.** The same for the maximum controlled priority. -/
theorem setMaxPrio_needs_own_task_cap {s s' : KState} {t ka k m : Nat} (h : Step (.user t (.setMaxPrio ka k m)) s s') :
    ∃ ca, s.slots (t, ka) = some ca ∧ ca.kind = .task ∧ ca.rights.has R_WRITE ∧ ca.obj = t := by
  cases h with
  | setMaxPrio hcur hca hcak hcaw hcao => exact ⟨_, hca, hcak, hcaw, hcao⟩

/-! ## The inbox model: what `send` / `recv` guarantee (SPEC-FOLLOWS-KERNEL-1 (9)) -/

/-- The inbox bounds of the kernel: every inbox holds at most `inboxCap` messages, every sender has at most `maxOutstanding` in flight. -/
structure InboxInv (s : KState) : Prop where
  len_ok : ∀ y, (s.inbox y).length ≤ inboxCap
  out_ok : ∀ y, s.outstanding y ≤ maxOutstanding

/-- Every transition other than `send` / `recv` leaves the inboxes and the in-flight counts alone. -/
theorem step_frame_inbox {e : Event} {s s' : KState} (h : Step e s s') :
    (s'.inbox = s.inbox ∧ s'.outstanding = s.outstanding) ∨ (∃ t a v, e = .user t (.send a v)) ∨
      (∃ t a, e = .user t (.recv a)) := by
  cases h with
  | send => exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  | recv => exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | signal => left; simp only [KState.doSignal]; split <;> simp [KState.setThread]
  | irq => left; simp only [KState.doSignal]; split <;> simp [KState.setThread]
  | schedule => left; simp [KState.preempt, KState.setThread]; split <;> simp [KState.setThread]
  | idle => left; simp [KState.preempt]; split <;> simp [KState.setThread]
  | domTick => left; simp [KState.preempt]; split <;> simp [KState.setThread]
  | _ => left; simp [KState.setThread]

/-- **inbox_step (unbounded).** Every transition keeps the inbox bounds: a send is refused when the inbox is full or the sender has
`maxOutstanding` messages in flight; a receive only lowers the counts. -/
theorem inbox_step {e : Event} {s s' : KState} (h : Step e s s') (hi : InboxInv s) : InboxInv s' := by
  rcases step_frame_inbox h with ⟨h1, h2⟩ | ⟨t0, a0, v0, he⟩ | ⟨t0, a0, he⟩
  · exact ⟨fun y => by rw [h1]; exact hi.len_ok y, fun y => by rw [h2]; exact hi.out_ok y⟩
  · subst he
    cases h with
    | @send s t a v c tr hcur hsl hk hw htr hlen hout =>
        refine ⟨fun y => ?_, fun y => ?_⟩
        · by_cases e : y = c.obj
          · subst e; simp [upd]; unfold inboxCap at *; omega
          · simp [upd, e]; exact hi.len_ok y
        · by_cases e : y = t0
          · subst e; simp [upd]; unfold maxOutstanding at *; omega
          · simp [upd, e]; exact hi.out_ok y
  · subst he
    cases h with
    | @recv s t a c f v rest hcur hsl hk hr hobj hq =>
        refine ⟨fun y => ?_, fun y => ?_⟩
        · by_cases e : y = t0
          · subst e; simp [upd, KState.setThread]; have := hi.len_ok y; rw [hq] at this; simp at this; omega
          · simp [upd, e, KState.setThread]; exact hi.len_ok y
        · by_cases e : y = f
          · subst e; simp [upd, KState.setThread]; have := hi.out_ok y; omega
          · simp [upd, e, KState.setThread]; exact hi.out_ok y

/-- **send_needs_write_cap.** A send is made through an endpoint capability with WRITE held by the sender, the inbox is the one of the
task the capability names, below the bound, and the sender is below its in-flight bound. -/
theorem send_needs_write_cap {s s' : KState} {t a v : Nat} (h : Step (.user t (.send a v)) s s') :
    ∃ c, s.slots (t, a) = some c ∧ c.kind = .endpoint ∧ c.rights.has R_WRITE ∧ (s.threads c.obj).isSome ∧
      (s.inbox c.obj).length < inboxCap ∧ s.outstanding t < maxOutstanding ∧
      s'.inbox c.obj = s.inbox c.obj ++ [(t, v)] ∧ ∀ y, y ≠ c.obj → s'.inbox y = s.inbox y := by
  cases h with
  | send hcur hsl hk hw htr hlen hout =>
      exact ⟨_, hsl, hk, hw, by simp [htr], hlen, hout, by simp [upd], fun y hy => by simp [upd, hy]⟩

/-- **recv_own_endpoint_only.** A receive is made through an endpoint capability with READ that names the CALLER (a task receives on its
own endpoint only), takes the OLDEST message, and touches no other inbox. -/
theorem recv_own_endpoint_only {s s' : KState} {t a : Nat} (h : Step (.user t (.recv a)) s s') :
    ∃ c f v rest, s.slots (t, a) = some c ∧ c.kind = .endpoint ∧ c.rights.has R_READ ∧ c.obj = t ∧
      s.inbox t = (f, v) :: rest ∧ s'.inbox t = rest ∧ (∀ y, y ≠ t → s'.inbox y = s.inbox y) ∧
      s'.outstanding f = s.outstanding f - 1 := by
  cases h with
  | recv hcur hsl hk hr hobj hq =>
      exact ⟨_, _, _, _, hsl, hk, hr, hobj, hq, by simp [upd, KState.setThread], fun y hy => by simp [upd, hy, KState.setThread],
        by simp [upd, KState.setThread]⟩

/-- **send_never_blocks.** The kernel's `send` never blocks the sender: it neither changes the running thread nor any thread. -/
theorem send_never_blocks {s s' : KState} {t a v : Nat} (h : Step (.user t (.send a v)) s s') :
    s'.cur = s.cur ∧ s'.threads = s.threads := by
  cases h with
  | send => exact ⟨rfl, rfl⟩

/-- **recv_never_blocks.** The kernel's `recv` never blocks the receiver (an empty inbox answers `WouldBlock` and changes nothing): the
running thread is the same and no thread changes its scheduling state. -/
theorem recv_never_blocks {s s' : KState} {t a : Nat} (h : Step (.user t (.recv a)) s s') :
    s'.cur = s.cur ∧ ∀ y, (s'.threads y).map (·.st) = (s.threads y).map (·.st) := by
  cases h with
  | recv => refine ⟨rfl, fun y => ?_⟩; simp only [KState.setThread]; split <;> simp_all [Option.map_map, Function.comp_def]

end Synthyrion.Spec
