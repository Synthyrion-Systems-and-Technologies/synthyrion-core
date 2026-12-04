(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A7 worked example: a boot description with a client, a server and one
   endpoint.  The client holds a send-only capability, the server a receive-only capability,
   each holds a capability to its own thread.  We prove the description is well formed and
   conforms to the policy, hence (theorems init_inv_caps, init_pas_refined, A5) every execution
   from this boot state keeps the invariant and the integrity guarantee. *)
theory Synthyrion_InitExample
  imports Synthyrion_Init
begin

definition G_ex :: aag where
  "G_ex ≡ ⦇ pol = (λa b. if a = b then UNIV
                         else if a = 1 ∧ b = 3 then {SyncSend}
                         else if a = 2 ∧ b = 3 then {Receive}
                         else {}),
            lab = (λx. if x = 10 ∨ x = 11 then 1 else if x = 20 ∨ x = 21 then 2
                       else if x = 30 then 3 else 0),
            ilab = (λ_. 0) ⦈"

definition d_ex :: capdl where
  "d_ex ≡ ⦇ cd_cnodes = [(10, 4), (20, 4)],
            cd_caps = [((10, 0), EndpointCap 30 0 {Write}), ((10, 1), ThreadCap 11), ((10, 2), CNodeCap 10),
                       ((20, 0), EndpointCap 30 0 {Read}),  ((20, 1), ThreadCap 21), ((20, 2), CNodeCap 20)],
            cd_tcbs = [(11, default_tcb⦇ tcb_croot := Some 10, tcb_dom := 1 ⦈),
                       (21, default_tcb⦇ tcb_croot := Some 20, tcb_dom := 2 ⦈)],
            cd_eps = [30], cd_ntfns = [], cd_idle = 99, cd_sched = [(1, 10), (2, 10)] ⦈"

lemma G_ex_wf: "pol_wf G_ex"
  unfolding pol_wf_def G_ex_def by (auto split: if_splits)

lemma d_ex_wf: "cd_wf d_ex"
  unfolding cd_wf_def d_ex_def init_state_def by auto

lemma pol_ex [simp]: "pol G_ex a b = (if a = b then UNIV else if a = 1 ∧ b = 3 then {SyncSend}
                         else if a = 2 ∧ b = 3 then {Receive} else {})"
  by (simp add: G_ex_def)
lemma lab_ex [simp]: "lab G_ex x = (if x = 10 ∨ x = 11 then 1 else if x = 20 ∨ x = 21 then 2
                       else if x = 30 then 3 else 0)"
  by (simp add: G_ex_def)
lemma ilab_ex [simp]: "ilab G_ex i = 0" by (simp add: G_ex_def)

lemma ex_c1: "pas_cap_ok G_ex 1 (EndpointCap 30 0 {Write})" by (simp add: pas_cap_ok_def)
lemma ex_c2: "pas_cap_ok G_ex 1 (ThreadCap 11)" by (simp add: pas_cap_ok_def)
lemma ex_c3: "pas_cap_ok G_ex 1 (CNodeCap 10)" by (simp add: pas_cap_ok_def)
lemma ex_c4: "pas_cap_ok G_ex 2 (EndpointCap 30 0 {Read})" by (simp add: pas_cap_ok_def)
lemma ex_c5: "pas_cap_ok G_ex 2 (ThreadCap 21)" by (simp add: pas_cap_ok_def)
lemma ex_c6: "pas_cap_ok G_ex 2 (CNodeCap 20)" by (simp add: pas_cap_ok_def)

lemma d_ex_ok: "cd_ok G_ex d_ex"
  unfolding cd_ok_def d_ex_def
  using G_ex_wf ex_c1 ex_c2 ex_c3 ex_c4 ex_c5 ex_c6 by (simp add: default_tcb_def)

theorem boot_example:
  "inv_caps (init_state d_ex) ∧ pas_refined G_ex (init_state d_ex)"
  using init_inv_caps[OF d_ex_wf] init_pas_refined[OF d_ex_ok] by blast

text ‹The check can fail: the same description under a policy that does not let the client
  send is rejected.›
definition G_bad :: aag where
  "G_bad ≡ G_ex⦇ pol := (λa b. if a = b then UNIV else if a = 2 ∧ b = 3 then {Receive} else {}) ⦈"

lemma pol_bad [simp]: "pol G_bad a b = (if a = b then UNIV else if a = 2 ∧ b = 3 then {Receive} else {})"
  by (simp add: G_bad_def)
lemma lab_bad [simp]: "lab G_bad x = lab G_ex x" by (simp add: G_bad_def)

lemma bad_policy_rejected: "¬ cd_ok G_bad d_ex"
proof
  assume "cd_ok G_bad d_ex"
  then have "pas_cap_ok G_bad (lab G_bad 10) (EndpointCap 30 0 {Write})"
    unfolding cd_ok_def by (auto simp: d_ex_def)
  then have "{SyncSend} ⊆ pol G_bad (lab G_bad 10) (lab G_bad 30)"
    unfolding pas_cap_ok_def by simp
  then show False by simp
qed

end
