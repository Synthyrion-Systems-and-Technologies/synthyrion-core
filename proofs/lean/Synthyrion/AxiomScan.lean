-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Lean
/-!
# Axiom scan: every theorem under a namespace depends only on the three standard axioms

Used by `Check.lean`. The template axioms of the extracted crates (`SynthyrionVmm.FunsExternal`,
`SynthyrionPmm.FunsExternal`: BTreeMap, `AddressSpace.*`, `FrameAllocator.alloc`, `last_mut`) are therefore
"used by no proven theorem" exactly when this scan passes: it fails, with the offending theorem and
axiom named, as soon as one proof reaches them (plant P17 shows it can fail).
-/
open Lean Elab Command

namespace Synthyrion

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Returns (number of theorems checked, the theorems that use a non-standard axiom). -/
def scanAxioms (pfx : Name) : CommandElabM (Nat × Array (Name × Array Name)) := do
  let env ← getEnv
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
    if pfx.isPrefixOf n && ci.isTheorem then acc.push n else acc
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.filter (fun a => !standardAxioms.contains a)
    if !extra.isEmpty then bad := bad.push (n, extra)
  return (names.size, bad)

/-- Fail unless every theorem under `pfx` is axiom-clean. -/
def requireAxiomClean (pfx : Name) : CommandElabM Unit := do
  let (n, bad) ← scanAxioms pfx
  if bad.isEmpty then
    logInfo m!"axiom scan: {n} theorems under {pfx}, none uses a non-standard axiom"
  else
    throwError "axiom scan FAILED: {bad.size} of {n} theorems use non-standard axioms: {bad}"

end Synthyrion
