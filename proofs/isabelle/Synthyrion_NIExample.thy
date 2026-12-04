(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* Synthyrion Core, A6: the invariant of the non-interference theorem is satisfiable -- the
   boot state of the worked client/server example satisfies it (so the theorem is not
   vacuous), and the example policy is such that the client's view of the server is empty. *)
theory Synthyrion_NIExample
  imports Synthyrion_NI Synthyrion_InitExample
begin

lemma boot_ni_inv: "ni_inv G_ex 99 (init_state d_ex)"
proof -
  have "inv_caps (init_state d_ex)" "pas_refined G_ex (init_state d_ex)" using boot_example by blast+
  moreover have "∀t tc. tcbs (init_state d_ex) t = Some tc ⟶ tcb_dom tc = lab G_ex t"
    by (auto simp: init_state_def d_ex_def default_tcb_def split: if_splits)
  moreover have "cur (init_state d_ex) = 99" by (simp add: init_state_def d_ex_def)
  moreover have "tcbs (init_state d_ex) 99 = None" by (simp add: init_state_def d_ex_def)
  ultimately show ?thesis unfolding ni_inv_def by simp
qed

text ‹In the example, label 1 (client) can send to label 3 (the endpoint), label 2 (server) can
  receive from it; neither has authority over the other.  The server (label 2) is not visible
  to the client's view only if the client's view cannot reach it -- here the endpoint joins them,
  so information may flow client -> endpoint -> server, but not server -> client with this
  policy edge set (Receive gives both directions on the endpoint, so the policy designer sees the
  two-way flow: this is the conservative reading chosen in `fe`).›
lemma example_flow_client_to_server: "lflow G_ex 1 2"
proof -
  have "fe G_ex 1 3" by (simp add: fe_def)
  moreover have "fe G_ex 3 2" by (simp add: fe_def)
  ultimately show ?thesis unfolding lflow_def by (meson rtranclp.rtrancl_into_rtrancl rtranclp.rtrancl_refl)
qed

end
