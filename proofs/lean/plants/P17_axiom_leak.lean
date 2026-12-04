-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion
import Synthyrion.AxiomScan
-- PLANT: a proof that reaches a template axiom (the opaque, BTreeMap-backed AddressSpace::new).
-- The axiom scan MUST fail on it. (Failing = `lake env lean` exits non-zero.)
namespace Synthyrion.PlantLeak
theorem leaks : ∃ x, AddressSpace.new 0#u64 = x := ⟨_, rfl⟩
end Synthyrion.PlantLeak
#eval Synthyrion.requireAxiomClean `Synthyrion
