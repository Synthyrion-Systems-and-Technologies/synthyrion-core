-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
/-!
# A5: the integrity theorem

seL4's integrity: in any transition performed by thread `t`, every component of the state that
changes is one `t` held authority over. Here authority is a capability in `t`'s own CNode:

* a memory / device / vault object changes only if `t` holds it with the write right (SIGN for the
  vault);
* a CNode slot or CDT edge changes only in `t`'s own CNode, in the CNode of a thread `t` holds a
  GRANT-able Task capability to, or -- deletion only -- among descendants of one of `t`'s slots;
* an IPC object changes only if `t` holds an endpoint capability to it;
* a thread record changes only if it is `t` itself, a thread `t` holds a Task write capability to,
  or a thread blocked on an IPC object `t` holds the endpoint capability to (the wake-up);
* an address space changes only if `t` holds a MAP Task capability to a thread living in it;
* the IRQ binding never changes;
* **no amplification**: every capability that appears is an attenuation of one that already existed.
-/
namespace Synthyrion.Spec
open Classical

def Holds (s : KState) (t : Nat) (k : ObjKind) (o : Nat) (r : Rights) : Prop :=
  ∃ i c, s.slots (t, i) = some c ∧ c.kind = k ∧ c.obj = o ∧ c.rights.has r

/-- Authority over IPC object `n`: a write or read capability of endpoint or notification kind. -/
def HoldsEp (s : KState) (t n : Nat) : Prop :=
  ∃ k, (k = .endpoint ∨ k = .notification) ∧ (Holds s t k n R_WRITE ∨ Holds s t k n R_READ)

theorem holdsEp_w {s : KState} {t a : Nat} {c : Cap} (hsl : s.slots (t, a) = some c)
    (hk : c.kind = .endpoint ∨ c.kind = .notification) (hw : c.rights.has R_WRITE) :
    HoldsEp s t c.obj := ⟨c.kind, hk, Or.inl ⟨a, c, hsl, rfl, rfl, hw⟩⟩

theorem holdsEp_r {s : KState} {t a : Nat} {c : Cap} (hsl : s.slots (t, a) = some c)
    (hk : c.kind = .endpoint ∨ c.kind = .notification) (hr : c.rights.has R_READ) :
    HoldsEp s t c.obj := ⟨c.kind, hk, Or.inr ⟨a, c, hsl, rfl, rfl, hr⟩⟩

def BlockedOn (st : TState) (n : Nat) : Prop :=
  st = .blockedSend n ∨ st = .blockedRecv n ∨ st = .blockedNtfn n

structure Integrity (t : Nat) (s s' : KState) : Prop where
  data : ∀ k o, s'.data k o ≠ s.data k o →
    (k = .memory ∨ k = .device ∨ k = .vault) ∧ Holds s t k o (writeRight k)
  slots : ∀ x, s'.slots x ≠ s.slots x →
    x.1 = t ∨ Holds s t .task x.1 R_GRANT ∨ (s'.slots x = none ∧ ∃ i, Desc s.parent x (t, i))
  parent : ∀ x, s'.parent x ≠ s.parent x →
    x.1 = t ∨ Holds s t .task x.1 R_GRANT ∨ ∃ i, Desc s.parent x (t, i)
  ipc : ∀ n, s'.ipc n ≠ s.ipc n → HoldsEp s t n
  threads : ∀ y, s'.threads y ≠ s.threads y →
    y = t ∨ Holds s t .task y R_WRITE ∨
      ∃ n th, s.threads y = some th ∧ BlockedOn th.st n ∧ HoldsEp s t n
  aspaces : ∀ a, s'.aspaces a ≠ s.aspaces a →
    ∃ i c tt, s.slots (t, i) = some c ∧ c.kind = .task ∧ c.rights.has R_MAP ∧
      s.threads c.obj = some tt ∧ tt.aspace = a
  irq : s'.irqBind = s.irqBind
  no_amp : ∀ x c', s'.slots x = some c' → s.slots x ≠ some c' →
    ∃ y c, s.slots y = some c ∧ c'.kind = c.kind ∧ c'.obj = c.obj ∧ c'.rights.sub c.rights

theorem setThread_changed {s : KState} {x y : Nat} (f : Thread → Thread)
    (h : (s.setThread x f).threads y ≠ s.threads y) : y = x := by
  refine Classical.byContradiction (fun hne => ?_)
  exact h (setThread_ne f hne)

theorem doSignal_integrity {s : KState} (hI : Inv s) (n t : Nat) (hn : HoldsEp s t n) :
    (∀ y, (s.doSignal n).threads y ≠ s.threads y →
      ∃ n' th, s.threads y = some th ∧ BlockedOn th.st n' ∧ HoldsEp s t n') ∧
    (∀ m, (s.doSignal n).ipc m ≠ s.ipc m → HoldsEp s t m) ∧
    (s.doSignal n).slots = s.slots ∧ (s.doSignal n).parent = s.parent ∧
    (s.doSignal n).data = s.data ∧ (s.doSignal n).aspaces = s.aspaces ∧
    (s.doSignal n).irqBind = s.irqBind := by
  unfold KState.doSignal
  split
  · rename_i w hq
    refine ⟨fun y h => absurd rfl h, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro m hm
    by_cases e : m = n
    · subst e; exact hn
    · exact absurd (by simp [upd, e]) hm
  · rename_i w r rs hq
    obtain ⟨thr, hr, hb⟩ := hI.ipc.nt_mem n w (r :: rs) r hq (by simp)
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · intro y h
      have := setThread_changed _ h
      subst this
      exact ⟨n, thr, hr, Or.inr (Or.inr hb), hn⟩
    · intro m hm
      by_cases e : m = n
      · subst e; exact hn
      · exact absurd (by simp [upd, e]) hm
  · exact ⟨fun y h => absurd rfl h, fun m h => absurd rfl h, rfl, rfl, rfl, rfl, rfl⟩

/-- THE integrity theorem: a user operation of `t` only changes what `t` has authority over. -/
theorem integrity_user {t : Nat} {op : Op} {s s' : KState} (hstep : Step (.user t op) s s')
    (hI : Inv s) : Integrity t s s' := by
  cases hstep with
  | @mint s t a b mask c hcur hsl hd =>
    refine ⟨fun k o h => absurd rfl h, ?_, ?_, fun n h => absurd rfl h,
      fun y h => absurd rfl h, fun a h => absurd rfl h, rfl, ?_⟩
    · intro x h
      by_cases e : x = (t, b)
      · subst e; exact Or.inl rfl
      · exact absurd (by simp [upd, e]) h
    · intro x h
      by_cases e : x = (t, b)
      · subst e; exact Or.inl rfl
      · exact absurd (by simp [upd, e]) h
    · intro x c' hx hne
      by_cases e : x = (t, b)
      · subst e
        simp only [upd, ite_true] at hx
        cases hx
        exact ⟨(t, a), c, hsl, rfl, rfl, Rights.and_sub _ _⟩
      · exact absurd (by simp [upd, e] at hx; exact hx) hne
  | @delete s t a c hcur hsl =>
    refine ⟨fun k o h => absurd rfl h, ?_, ?_, fun n h => absurd rfl h,
      fun y h => absurd rfl h, fun a h => absurd rfl h, rfl, ?_⟩
    · intro x h
      by_cases e : x = (t, a)
      · subst e; exact Or.inl rfl
      · exact absurd (by simp [upd, e]) h
    · intro x h
      by_cases e : x = (t, a)
      · subst e; exact Or.inl rfl
      · by_cases hp : s.parent x = some (t, a)
        · exact Or.inr (Or.inr ⟨a, Desc.step hp⟩)
        · exact absurd (by simp [e, hp]) h
    · intro x c' hx hne
      by_cases e : x = (t, a)
      · subst e; simp [upd] at hx
      · exact absurd (by simp [upd, e] at hx; exact hx) hne
  | @revoke s t a c hcur hsl =>
    refine ⟨fun k o h => absurd rfl h, ?_, ?_, fun n h => absurd rfl h,
      fun y h => absurd rfl h, fun a h => absurd rfl h, rfl, ?_⟩
    · intro x h
      by_cases hD : Desc s.parent x (t, a)
      · exact Or.inr (Or.inr ⟨by simp [hD], a, hD⟩)
      · exact absurd (by simp [hD]) h
    · intro x h
      by_cases hD : Desc s.parent x (t, a)
      · exact Or.inr (Or.inr ⟨a, hD⟩)
      · exact absurd (by simp [hD]) h
    · intro x c' hx hne
      by_cases hD : Desc s.parent x (t, a)
      · simp [hD] at hx
      · exact absurd (by simp [hD] at hx; exact hx) hne
  | @grant s t a k d mask c ct hcur hsl hg hct hk hgt hd =>
    refine ⟨fun k o h => absurd rfl h, ?_, ?_, fun n h => absurd rfl h,
      fun y h => absurd rfl h, fun a h => absurd rfl h, rfl, ?_⟩
    · intro x h
      by_cases e : x = (ct.obj, d)
      · subst e; exact Or.inr (Or.inl ⟨k, ct, hct, hk, rfl, hgt⟩)
      · exact absurd (by simp [upd, e]) h
    · intro x h
      by_cases e : x = (ct.obj, d)
      · subst e; exact Or.inr (Or.inl ⟨k, ct, hct, hk, rfl, hgt⟩)
      · exact absurd (by simp [upd, e]) h
    · intro x c' hx hne
      by_cases e : x = (ct.obj, d)
      · subst e
        simp only [upd, ite_true] at hx
        cases hx
        exact ⟨(t, a), c, hsl, rfl, rfl, Rights.and_sub _ _⟩
      · exact absurd (by simp [upd, e] at hx; exact hx) hne
  | @write s t a v c hcur hsl hk hw hex =>
    refine ⟨?_, fun x h => absurd rfl h, fun x h => absurd rfl h, fun n h => absurd rfl h,
      fun y h => absurd rfl h, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro k' o h
    by_cases e : k' = c.kind ∧ o = c.obj
    · obtain ⟨e1, e2⟩ := e
      subst e1; subst e2
      exact ⟨hk, a, c, hsl, rfl, rfl, hw⟩
    · exact absurd (by simp [e]) h
  | @send s t a v c tr hcur hsl hk hw htr hlen hout =>
    exact ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, fun y h => absurd rfl h, fun a h => absurd rfl h, rfl,
      fun x c' hx hne => absurd hx hne⟩
  | @recv s t a c f v rest hcur hsl hk hr hobj hq =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, ?_, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro y h
    have := setThread_changed _ h
    subst this; exact Or.inl rfl
  | @signal s t a c hcur hsl hk hw =>
    have hn : HoldsEp s t c.obj := holdsEp_w hsl (Or.inr hk) hw
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := doSignal_integrity hI c.obj t hn
    refine ⟨fun k o h => absurd (by rw [h5]) h, fun x h => absurd (by rw [h3]) h,
      fun x h => absurd (by rw [h4]) h, h2, ?_, fun a h => absurd (by rw [h6]) h, h7,
      fun x c' hx hne => absurd (by rw [h3] at hx; exact hx) hne⟩
    intro y h
    obtain ⟨n', th, h8, h9, h10⟩ := h1 y h
    exact Or.inr (Or.inr ⟨n', th, h8, h9, h10⟩)
  | @waitLatched s t a c w hcur hsl hk hr' hq hw =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h, ?_, ?_,
      fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    · intro n h
      by_cases e : n = c.obj
      · subst e; exact holdsEp_r hsl (Or.inr hk) hr'
      · exact absurd (by simp [upd, e]) h
    · intro y h
      have := setThread_changed _ h
      subst this; exact Or.inl rfl
  | @waitBlock s t a c ws hcur hsl hk hr' hq hall =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h, ?_, ?_,
      fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    · intro n h
      by_cases e : n = c.obj
      · subst e; exact holdsEp_r hsl (Or.inr hk) hr'
      · exact absurd (by simp [upd, e]) h
    · intro y h
      have := setThread_changed _ h
      subst this; exact Or.inl rfl
  | @setPrio s t ka k p ca c th tt hcur hca hcak hcaw hcao hsl hk hw hth htt hp1 =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, ?_, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro y h
    have := setThread_changed _ h
    subst this; exact Or.inr (Or.inl ⟨k, c, hsl, hk, rfl, hw⟩)
  | @setMaxPrio s t ka k m ca c th hcur hca hcak hcaw hcao hsl hk hw hth hm =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, ?_, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro y h
    have := setThread_changed _ h
    subst this; exact Or.inr (Or.inl ⟨k, c, hsl, hk, rfl, hw⟩)
  | @map s t k f vaddr r ct cf tt asp hcur hct hk hm hcf hkf hmf hsub hwx htt hasp hnone =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, fun y h => absurd rfl h, ?_, rfl, fun x c' hx hne => absurd hx hne⟩
    intro a h
    by_cases e : a = tt.aspace
    · subst e; exact ⟨k, ct, tt, hct, hk, hm, htt, rfl⟩
    · exact absurd (by simp [upd, e]) h
  | @fault s t fl hcur =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, ?_, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro y h
    have := setThread_changed _ h
    subst this; exact Or.inl rfl
  | @faultReply s t k c tt fl hcur hsl hk hw htt hf =>
    refine ⟨fun k o h => absurd rfl h, fun x h => absurd rfl h, fun x h => absurd rfl h,
      fun n h => absurd rfl h, ?_, fun a h => absurd rfl h, rfl, fun x c' hx hne => absurd hx hne⟩
    intro y h
    have := setThread_changed _ h
    subst this; exact Or.inr (Or.inl ⟨k, c, hsl, hk, rfl, hw⟩)

/-- Kernel events (scheduling, IRQ delivery) confer no authority: the capability store, the CDT,
object data, address spaces and the IRQ binding are untouched, and IRQ delivery can only wake
threads blocked on the bound notification. -/
theorem sched_no_authority {s s' : KState} (hstep : Step .sched s s') :
    s'.slots = s.slots ∧ s'.parent = s.parent ∧ s'.data = s.data ∧ s'.aspaces = s.aspaces ∧
    s'.ipc = s.ipc ∧ s'.irqBind = s.irqBind := by
  cases hstep with
  | schedule _ _ _ _ => unfold KState.preempt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | idle _ => unfold KState.preempt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem doSignal_frame (s : KState) (n : Nat) :
    (s.doSignal n).slots = s.slots ∧ (s.doSignal n).parent = s.parent ∧
    (s.doSignal n).data = s.data ∧ (s.doSignal n).aspaces = s.aspaces ∧
    (s.doSignal n).irqBind = s.irqBind := by
  unfold KState.doSignal
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem irq_no_authority {s s' : KState} {n : Nat} (hstep : Step (.irq n) s s') :
    s'.slots = s.slots ∧ s'.parent = s.parent ∧ s'.data = s.data ∧ s'.aspaces = s.aspaces ∧
    s'.irqBind = s.irqBind := by
  cases hstep with
  | @irq s n b hb => exact doSignal_frame s b

end Synthyrion.Spec
