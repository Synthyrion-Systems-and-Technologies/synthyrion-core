-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.InvStep
open Synthyrion.Spec
-- PLANT: a granted/minted child capability gets `rights ||| m` (WIDENED) instead of `rights &&& m`.
-- The CDT invariant must NOT survive; the proof reuses the real lemma and must be rejected.
theorem plant_grant_widens {s : KState} (h : CapInv s) (src dst : SlotRef) (c : Cap) (m : Rights)
    (hsrc : s.slots src = some c) (hdst : s.slots dst = none) (hown : (s.threads dst.1).isSome) :
    CapInv { s with slots := upd s.slots dst (some { c with rights := c.rights ||| m }),
                    parent := upd s.parent dst (some src) } :=
  capInv_add h src dst c m hsrc hdst hown
