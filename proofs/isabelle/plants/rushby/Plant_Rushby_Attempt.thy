(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: show the leaking step satisfies the unwinding conditions (local respect fails) *)
theory Plant_Rushby_Attempt
  imports SYNTHYRION_Plants_Convict.Plant_Convict
begin

interpretation leaky: unwinding leak_step "λa. case a of Leak ⇒ True | Noop ⇒ False"
    "λd1 d2. d1 = d2 ∨ (d1 = False ∧ d2 = True)" "λu s t. if u then s = t else fst s = fst t"
  by unfold_locales (auto split: act.splits)

end
