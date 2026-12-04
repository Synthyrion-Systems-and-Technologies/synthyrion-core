-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Rights
open Synthyrion.Spec
-- PLANT: attenuation WIDENS. False; must be rejected.
theorem plant_widen (a m : Rights) : a.sub (a &&& m) := Rights.and_sub a m
