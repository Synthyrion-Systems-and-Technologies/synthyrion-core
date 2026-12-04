-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.NIFault2
open Synthyrion.Spec Synthyrion.NIFault
-- PLANT: an IRQ line bound to a notification of an UNRELATED domain (no policy link).
-- Local respect must fail: the notification may be observed by a domain the IRQ cannot reach.
theorem plant_irq_no_policy (cfg : Cfg) (s : KState) (n b u : Nat) (hb : s.irqBind n = some b)
    (hn : ¬ cfg.fl (cfg.domI n) u) (hq : ∃ w, s.ipc b = some (.ntfn w [])) :
    eqvC cfg u s (s.doSignal b) := by
  apply doSignal_lr
  · done
  · intro r w rs h
    obtain ⟨w0, h0⟩ := hq
    rw [h0] at h
    cases h
