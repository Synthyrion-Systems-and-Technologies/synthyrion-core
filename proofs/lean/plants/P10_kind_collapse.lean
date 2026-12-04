-- SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
-- Copyright 2026 Synthyrion Systems and Technologies
import Synthyrion.Refine.Caps
open Synthyrion.Refine.Caps
-- PLANT: the Rust Notification kind is the same as an Endpoint (the old collapsed model). False now.
theorem plant_kind_collapse : absKind synthyrion_caps.ObjKind.Notification = Synthyrion.Spec.ObjKind.endpoint := rfl
