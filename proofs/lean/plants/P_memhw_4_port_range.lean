-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.HwAuth
open Synthyrion.Spec
-- PLANT (PROOF-MEM-HW): an I/O access logged with only the lower bound checked. The port-log invariant (every access inside its range) must not survive.
theorem plant_hw_port_upper {s : HW} (h : HInv s) {t port lo hi o : Nat} (hp : s.ports o = some (lo, hi)) (hlo : lo ≤ port) :
    HInv { s with portLog := ⟨t, port, false, o⟩ :: s.portLog } := by
  refine ⟨h.kern, h.sane, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with he | he
  · subst he; exact ⟨lo, hi, hp, hlo, by omega⟩
  · exact h.logOk e he
