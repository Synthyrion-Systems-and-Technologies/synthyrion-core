-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Spec.Rights
open Synthyrion.Spec
-- CONTROL: the true statement. Must be accepted.
theorem control_narrow (a m : Rights) : (a &&& m).sub a := Rights.and_sub a m
