-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
import Synthyrion.Spec.Integrity
/-!
# Hardware authority: IRQ handlers, IOPort ranges, IOMMU spaces (PROOF-MEM-HW, F18 / F19 / F20)

Authority lemmas over the SAME capability slots as `Spec.Step` (`HW.k : KState`): only a holder of the right capability can bind,
acknowledge, clear or fire an interrupt line, access an I/O port, or map / unmap an I/O page. Modelled on the kernel's own rules
(`microkernel/src/irqctl.rs`, `ioport.rs`, `iospace.rs`; all guards are the ones those functions apply to the capability found in the
CALLER'S OWN CSpace):

* IRQ  (F18): a handler capability is a Device capability with READ and WRITE whose object is a LIVE handler (`live`: handler object ->
  line). `irqBind` also needs a Notification capability with WRITE (the signal capability) and an unbound line; `irqAck`, `irqClear`
  need only the handler; `irqFire` (delivery through the handler: `irq_fired_via`) needs a bound, unmasked line, masks it and signals.
* IOPort (F19): an IOPort capability is a Device capability over an object with a range `[lo, hi)` (`ports`, fixed after issue);
  `in` needs READ, `out` needs WRITE, the whole port inside the range; the access is LOGGED (the kernel decides, the arch acts).
* IOSpace (F20): a space capability is a Device capability with MAP over a live space; `ioMap` also needs a Memory capability with MAP
  on the frame (WRITE for a writable mapping), refuses an already mapped iova; `ioUnmap` needs MAP on the space.

Issuing handlers / ranges / spaces and revoking them (the control authorities) is NOT modelled here (it changes the capability tables:
the capability-space lanes own it); `live`, `ports` and the space set are the issued state.

Strength: SPEC LEVEL (an abstract transition system, not a refinement of the Rust), UNBOUNDED (all states, all runs).
-/
namespace Synthyrion.Spec
open Classical

structure PortEv where
  actor : Nat
  port : Nat
  write : Bool
  obj : Nat

/-- The hardware-facing state: the kernel state (capability slots, IRQ bindings, IPC objects) plus the device tables. -/
structure HW where
  k : KState
  /-- line -> masked (delivered and not yet acknowledged) -/
  masked : Nat → Bool
  /-- live IRQ handler object -> the line it controls -/
  live : Nat → Option Nat
  /-- IOPort object -> the range `[lo, hi)` it covers -/
  ports : Nat → Option (Nat × Nat)
  /-- the accesses the kernel decided to allow (newest first) -/
  portLog : List PortEv
  /-- live IOSpace object -> iova -> (frame, writable) -/
  iomap : Nat → Option (Nat → Option (Nat × Bool))
  /-- notifications signalled by interrupt delivery (newest first) -/
  signals : List Nat

inductive HOp
  | irqBind (kh ks : Nat)
  | irqAck (kh : Nat)
  | irqClear (kh : Nat)
  | irqFire (kh : Nat)
  | portIn (kp port : Nat)
  | portOut (kp port : Nat)
  | ioMap (ks kf iova : Nat) (w : Bool)
  | ioUnmap (ks iova : Nat)

/-- `HStep t op s s'`: thread `t`, the current thread, performs `op` through capabilities in its own CNode. A refused call has no
transition (the implementation answers an error and changes nothing). -/
inductive HStep : Nat → HOp → HW → HW → Prop
  | irqBind {s : HW} {t kh ks ch cs line} :
      s.k.cur = some t → s.k.slots (t, kh) = some ch → ch.kind = .device → ch.rights.has R_READ → ch.rights.has R_WRITE →
      s.live ch.obj = some line → s.k.slots (t, ks) = some cs → cs.kind = .notification → cs.rights.has R_WRITE →
      s.k.irqBind line = none →
      HStep t (.irqBind kh ks) s { s with k := { s.k with irqBind := upd s.k.irqBind line (some cs.obj) } }
  | irqAck {s : HW} {t kh ch line} :
      s.k.cur = some t → s.k.slots (t, kh) = some ch → ch.kind = .device → ch.rights.has R_READ → ch.rights.has R_WRITE →
      s.live ch.obj = some line →
      HStep t (.irqAck kh) s { s with masked := upd s.masked line false }
  | irqClear {s : HW} {t kh ch line n} :
      s.k.cur = some t → s.k.slots (t, kh) = some ch → ch.kind = .device → ch.rights.has R_READ → ch.rights.has R_WRITE →
      s.live ch.obj = some line → s.k.irqBind line = some n →
      HStep t (.irqClear kh) s
        { s with k := { s.k with irqBind := upd s.k.irqBind line none }, masked := upd s.masked line false }
  | irqFire {s : HW} {t kh ch line n} :
      s.k.cur = some t → s.k.slots (t, kh) = some ch → ch.kind = .device → ch.rights.has R_READ → ch.rights.has R_WRITE →
      s.live ch.obj = some line → s.k.irqBind line = some n → s.masked line = false →
      HStep t (.irqFire kh) s
        { s with k := s.k.doSignal n, masked := upd s.masked line true, signals := n :: s.signals }
  | portIn {s : HW} {t kp port c lo hi} :
      s.k.cur = some t → s.k.slots (t, kp) = some c → c.kind = .device → c.rights.has R_READ →
      s.ports c.obj = some (lo, hi) → lo ≤ port → port < hi →
      HStep t (.portIn kp port) s { s with portLog := ⟨t, port, false, c.obj⟩ :: s.portLog }
  | portOut {s : HW} {t kp port c lo hi} :
      s.k.cur = some t → s.k.slots (t, kp) = some c → c.kind = .device → c.rights.has R_WRITE →
      s.ports c.obj = some (lo, hi) → lo ≤ port → port < hi →
      HStep t (.portOut kp port) s { s with portLog := ⟨t, port, true, c.obj⟩ :: s.portLog }
  | ioMap {s : HW} {t ks kf iova w cs cf tbl} :
      s.k.cur = some t → s.k.slots (t, ks) = some cs → cs.kind = .device → cs.rights.has R_MAP →
      s.iomap cs.obj = some tbl → s.k.slots (t, kf) = some cf → cf.kind = .memory → cf.rights.has R_MAP →
      (w = true → cf.rights.has R_WRITE) → tbl iova = none →
      HStep t (.ioMap ks kf iova w) s
        { s with iomap := upd s.iomap cs.obj (some (upd tbl iova (some (cf.obj, w)))) }
  | ioUnmap {s : HW} {t ks iova cs tbl} :
      s.k.cur = some t → s.k.slots (t, ks) = some cs → cs.kind = .device → cs.rights.has R_MAP →
      s.iomap cs.obj = some tbl → (tbl iova).isSome →
      HStep t (.ioUnmap ks iova) s
        { s with iomap := upd s.iomap cs.obj (some (upd tbl iova none)) }

/-! ## Frame facts -/

theorem Inv.of_irqBind {s : KState} (h : Inv s) (f : Nat → Option Nat) : Inv { s with irqBind := f } := by
  refine ⟨?_, h.sched.of_eq rfl rfl, h.ipc.of_eq rfl rfl, h.asp.of_eq rfl⟩
  exact capInv_frame h.caps rfl rfl (fun k o ho => by cases k <;> exact ho) (fun _ ht => ht)

/-- The kernel part of every hardware step is either unchanged, an IRQ-binding edit, or the existing `Step.irq` delivery. -/
theorem hstep_inv {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s') (h : Inv s.k) : Inv s'.k := by
  cases hs with
  | irqBind => exact Inv.of_irqBind h _
  | irqAck => exact h
  | irqClear => exact Inv.of_irqBind h _
  | irqFire hcur hh hk hr hw hl hb hm => exact inv_step (Step.irq (s := s.k) hb) h
  | portIn => exact h
  | portOut => exact h
  | ioMap => exact h
  | ioUnmap => exact h

/-- **hw_no_amplification (per step).** No hardware operation creates, widens or moves a capability: slots and the derivation tree
are exactly as before. -/
theorem hw_no_amplification {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s') :
    s'.k.slots = s.k.slots ∧ s'.k.parent = s.k.parent := by
  cases hs with
  | irqFire hcur hh hk hr hw hl hb hm =>
      have := irq_no_authority (Step.irq (s := s.k) hb)
      exact ⟨this.1, this.2.1⟩
  | _ => exact ⟨rfl, rfl⟩

/-! ## The invariant and its preservation -/

structure HInv (s : HW) : Prop where
  kern : Inv s.k
  /-- every issued IOPort range is a non-empty range inside the 16-bit port space -/
  sane : ∀ o lo hi, s.ports o = some (lo, hi) → lo < hi ∧ hi ≤ 65536
  /-- every access the kernel ever allowed lies inside the range of the IOPort object it was allowed through -/
  logOk : ∀ e, e ∈ s.portLog → ∃ lo hi, s.ports e.obj = some (lo, hi) ∧ lo ≤ e.port ∧ e.port < hi

theorem hinv_step {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s') (h : HInv s) : HInv s' := by
  have hk := hstep_inv hs h.kern
  cases hs with
  | irqBind => exact ⟨hk, h.sane, h.logOk⟩
  | irqAck => exact ⟨hk, h.sane, h.logOk⟩
  | irqClear => exact ⟨hk, h.sane, h.logOk⟩
  | irqFire => exact ⟨hk, h.sane, h.logOk⟩
  | @portIn s t kp port c lo hi hcur hc hkd hr hp hlo hhi =>
      refine ⟨hk, h.sane, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst he; exact ⟨lo, hi, hp, hlo, hhi⟩
      · exact h.logOk e he
  | @portOut s t kp port c lo hi hcur hc hkd hr hp hlo hhi =>
      refine ⟨hk, h.sane, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · subst he; exact ⟨lo, hi, hp, hlo, hhi⟩
      · exact h.logOk e he
  | ioMap => exact ⟨hk, h.sane, h.logOk⟩
  | ioUnmap => exact ⟨hk, h.sane, h.logOk⟩

/-- Runs of the hardware-facing system (any event is a `HStep` by some thread). -/
inductive HReach (s0 : HW) : HW → Prop
  | refl : HReach s0 s0
  | step {t op s s'} : HReach s0 s → HStep t op s s' → HReach s0 s'

/-- **hinv_reach (unbounded).** Every run from an invariant state keeps the whole-kernel invariant `Inv`, sane port ranges and a
sound port log. -/
theorem hinv_reach {s0 s : HW} (h0 : HInv s0) (hr : HReach s0 s) : HInv s := by
  induction hr with
  | refl => exact h0
  | step _ hs ih => exact hinv_step hs ih

/-- **port_log_in_range (unbounded).** In every reachable state every I/O access the kernel ever allowed is inside the range of the
IOPort object it went through. -/
theorem port_log_in_range {s0 s : HW} (h0 : HInv s0) (hr : HReach s0 s) {e : PortEv} (he : e ∈ s.portLog) :
    ∃ lo hi, s.ports e.obj = some (lo, hi) ∧ lo ≤ e.port ∧ e.port < hi :=
  (hinv_reach h0 hr).logOk e he

/-- **port_log_in_port_space (unbounded).** …and therefore inside the 16-bit port space. -/
theorem port_log_in_port_space {s0 s : HW} (h0 : HInv s0) (hr : HReach s0 s) {e : PortEv} (he : e ∈ s.portLog) :
    e.port < 65536 := by
  obtain ⟨lo, hi, hp, _, hhi⟩ := port_log_in_range h0 hr he
  have := ((hinv_reach h0 hr).sane _ lo hi hp).2
  omega

/-! ## Authority: only a holder of the right capability -/

/-- **irq_binding_needs_handler_cap.** A step that changes the IRQ binding of any line is performed by the current thread through a
Device capability with READ and WRITE in its own CNode whose object is the live handler of ONE line, and changes the binding of
that line only. -/
theorem irq_binding_needs_handler_cap {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s')
    (hch : s'.k.irqBind ≠ s.k.irqBind) :
    ∃ kh ch line, s.k.cur = some t ∧ s.k.slots (t, kh) = some ch ∧ ch.kind = .device ∧ ch.rights.has R_READ ∧
      ch.rights.has R_WRITE ∧ s.live ch.obj = some line ∧ ∀ l, l ≠ line → s'.k.irqBind l = s.k.irqBind l := by
  cases hs with
  | irqBind hcur hh hk hr hw hl _ _ _ _ => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, fun l hl' => by simp [upd, hl']⟩
  | irqClear hcur hh hk hr hw hl _ => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, fun l hl' => by simp [upd, hl']⟩
  | irqAck => exact absurd rfl hch
  | irqFire hcur hh hk hr hw hl hb hm =>
      exact absurd (irq_no_authority (Step.irq (s := s.k) hb)).2.2.2.2 hch
  | portIn => exact absurd rfl hch
  | portOut => exact absurd rfl hch
  | ioMap => exact absurd rfl hch
  | ioUnmap => exact absurd rfl hch

/-- **irq_ack_needs_handler_cap.** Only a holder of the live handler capability (READ and WRITE) of a line can change that line's
mask (acknowledge, clear, or the delivery that sets it); no other line's mask moves. -/
theorem irq_mask_needs_handler_cap {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s')
    (hch : s'.masked ≠ s.masked) :
    ∃ kh ch line, s.k.cur = some t ∧ s.k.slots (t, kh) = some ch ∧ ch.kind = .device ∧ ch.rights.has R_READ ∧
      ch.rights.has R_WRITE ∧ s.live ch.obj = some line ∧ ∀ l, l ≠ line → s'.masked l = s.masked l := by
  cases hs with
  | irqAck hcur hh hk hr hw hl => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, fun l hl' => by simp [upd, hl']⟩
  | irqClear hcur hh hk hr hw hl _ => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, fun l hl' => by simp [upd, hl']⟩
  | irqFire hcur hh hk hr hw hl hb hm => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, fun l hl' => by simp [upd, hl']⟩
  | irqBind => exact absurd rfl hch
  | portIn => exact absurd rfl hch
  | portOut => exact absurd rfl hch
  | ioMap => exact absurd rfl hch
  | ioUnmap => exact absurd rfl hch

/-- **irq_bind_needs_signal_cap.** A binding is only ever CREATED to a notification the binder holds a Notification capability with
WRITE for (the signal capability), and only on an unbound line. -/
theorem irq_bind_needs_signal_cap {t kh ks : Nat} {s s' : HW} (hs : HStep t (.irqBind kh ks) s s') :
    ∃ cs line, s.k.slots (t, ks) = some cs ∧ cs.kind = .notification ∧ cs.rights.has R_WRITE ∧
      s.k.irqBind line = none ∧ s'.k.irqBind line = some cs.obj := by
  cases hs with
  | irqBind hcur hh hk hr hw hl hs' hkn hws hnone => exact ⟨_, _, hs', hkn, hws, hnone, by simp [upd]⟩

/-- **irq_delivery_needs_handler_and_binding.** An interrupt signal is raised only by a holder of the live handler of a line, only
for a line that is BOUND, only to the notification it is bound to, and only while it is unmasked; delivery masks the line. -/
theorem irq_delivery_needs_handler_and_binding {t kh : Nat} {s s' : HW} (hs : HStep t (.irqFire kh) s s') :
    ∃ ch line n, s.k.cur = some t ∧ s.k.slots (t, kh) = some ch ∧ ch.kind = .device ∧ ch.rights.has R_READ ∧
      ch.rights.has R_WRITE ∧ s.live ch.obj = some line ∧ s.k.irqBind line = some n ∧ s.masked line = false ∧
      s'.signals = n :: s.signals ∧ s'.masked line = true := by
  cases hs with
  | irqFire hcur hh hk hr hw hl hb hm => exact ⟨_, _, _, hcur, hh, hk, hr, hw, hl, hb, hm, rfl, by simp [upd]⟩

/-- **signals_only_by_delivery.** The list of interrupt signals grows only through the delivery step above. -/
theorem signals_only_by_delivery {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s')
    (hch : s'.signals ≠ s.signals) : ∃ kh, op = .irqFire kh := by
  cases hs with
  | irqFire => exact ⟨_, rfl⟩
  | irqBind => exact absurd rfl hch
  | irqAck => exact absurd rfl hch
  | irqClear => exact absurd rfl hch
  | portIn => exact absurd rfl hch
  | portOut => exact absurd rfl hch
  | ioMap => exact absurd rfl hch
  | ioUnmap => exact absurd rfl hch

/-- **port_access_needs_cap.** The kernel allows an I/O access only for the current thread, through a Device capability it holds
with READ (`in`) or WRITE (`out`) over an IOPort object whose range holds the port; the access is logged with that actor and object. -/
theorem port_access_needs_cap {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s')
    (hch : s'.portLog ≠ s.portLog) :
    ∃ ev kp c lo hi, s'.portLog = ev :: s.portLog ∧ ev.actor = t ∧ ev.obj = c.obj ∧
      s.k.cur = some t ∧ s.k.slots (t, kp) = some c ∧ c.kind = .device ∧
      (ev.write = false → c.rights.has R_READ) ∧ (ev.write = true → c.rights.has R_WRITE) ∧
      s.ports c.obj = some (lo, hi) ∧ lo ≤ ev.port ∧ ev.port < hi := by
  cases hs with
  | portIn hcur hc hk hr hp hlo hhi =>
      exact ⟨_, _, _, _, _, rfl, rfl, rfl, hcur, hc, hk, fun _ => hr, fun h => by simp at h, hp, hlo, hhi⟩
  | portOut hcur hc hk hw hp hlo hhi =>
      exact ⟨_, _, _, _, _, rfl, rfl, rfl, hcur, hc, hk, fun h => by simp at h, fun _ => hw, hp, hlo, hhi⟩
  | irqBind => exact absurd rfl hch
  | irqAck => exact absurd rfl hch
  | irqClear => exact absurd rfl hch
  | irqFire => exact absurd rfl hch
  | ioMap => exact absurd rfl hch
  | ioUnmap => exact absurd rfl hch

/-- **iospace_change_needs_map_cap.** A step that changes any I/O page table is performed through a Device capability with MAP over
a live space in the actor's own CNode, and changes only that space. -/
theorem iospace_change_needs_map_cap {t : Nat} {op : HOp} {s s' : HW} (hs : HStep t op s s')
    (hch : s'.iomap ≠ s.iomap) :
    ∃ ks cs tbl, s.k.cur = some t ∧ s.k.slots (t, ks) = some cs ∧ cs.kind = .device ∧ cs.rights.has R_MAP ∧
      s.iomap cs.obj = some tbl ∧ ∀ o, o ≠ cs.obj → s'.iomap o = s.iomap o := by
  cases hs with
  | ioMap hcur hcs hk hr htbl _ _ _ _ _ => exact ⟨_, _, _, hcur, hcs, hk, hr, htbl, fun o ho => by simp [upd, ho]⟩
  | ioUnmap hcur hcs hk hr htbl _ => exact ⟨_, _, _, hcur, hcs, hk, hr, htbl, fun o ho => by simp [upd, ho]⟩
  | irqBind => exact absurd rfl hch
  | irqAck => exact absurd rfl hch
  | irqClear => exact absurd rfl hch
  | irqFire => exact absurd rfl hch
  | portIn => exact absurd rfl hch
  | portOut => exact absurd rfl hch

/-- **iospace_map_needs_frame_cap.** A DMA mapping installs `(frame, w)` where the frame is the object of a Memory capability with
MAP the actor holds, a WRITABLE mapping needs WRITE on that capability, and the iova was unmapped (no silent replacement). -/
theorem iospace_map_needs_frame_cap {t ks kf iova : Nat} {w : Bool} {s s' : HW}
    (hs : HStep t (.ioMap ks kf iova w) s s') :
    ∃ cs cf tbl, s.k.cur = some t ∧ s.k.slots (t, ks) = some cs ∧ cs.kind = .device ∧ cs.rights.has R_MAP ∧
      s.iomap cs.obj = some tbl ∧ s.k.slots (t, kf) = some cf ∧ cf.kind = .memory ∧ cf.rights.has R_MAP ∧
      (w = true → cf.rights.has R_WRITE) ∧ tbl iova = none ∧
      s'.iomap cs.obj = some (upd tbl iova (some (cf.obj, w))) := by
  cases hs with
  | ioMap hcur hcs hk hr htbl hcf hkf hmf hw hnone =>
      exact ⟨_, _, _, hcur, hcs, hk, hr, htbl, hcf, hkf, hmf, hw, hnone, by simp [upd]⟩

/-- **iospace_unmap_removes.** After an unmap the iova has no translation in that space and every other space is untouched. -/
theorem iospace_unmap_removes {t ks iova : Nat} {s s' : HW} (hs : HStep t (.ioUnmap ks iova) s s') :
    ∃ cs tbl', s.k.slots (t, ks) = some cs ∧ cs.rights.has R_MAP ∧ s'.iomap cs.obj = some tbl' ∧ tbl' iova = none ∧
      ∀ o, o ≠ cs.obj → s'.iomap o = s.iomap o := by
  cases hs with
  | @ioUnmap s t ks iova cs tbl hcur hcs hk hr htbl hsome =>
      exact ⟨cs, upd tbl iova none, hcs, hr, by simp [upd], by simp [upd], fun o ho => by simp [upd, ho]⟩

end Synthyrion.Spec
