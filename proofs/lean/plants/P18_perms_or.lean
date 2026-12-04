-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.VmmPerms
open Aeneas Aeneas.Std Synthyrion.Refine.VmmPerms
-- PLANT: effective permissions fold the W bits with OR instead of AND (a writable leaf under a
-- read-only parent would become writable). The loop spec must not survive the swap.
def effSpecOr (pb : Std.U64) : List Std.U64 → Bool → Bool → Bool → Option synthyrion_vmm.EffectivePerms
  | [], w, u, nx => some { readable := true, writable := w, executable := ¬ nx, user := u, page_bytes := pb }
  | e :: es, w, u, nx =>
      if bitSet e 1#64 then
        effSpecOr pb es (w || bitSet e 2#64) (u && bitSet e 4#64) (nx || bitSet e 9223372036854775808#64)
      else none

theorem plant_or (pb : Std.U64) (iter0 : core.slice.iter.Iter Std.U64) (w u nx : Bool)
    (hi : iter0.i ≤ iter0.slice.val.length) :
    synthyrion_vmm.effective_perms_loop0 iter0 pb w u nx ⦃ r =>
      r = effSpecOr pb (iter0.slice.val.drop iter0.i) w u nx ⦄ := loop0_spec pb iter0 w u nx hi
