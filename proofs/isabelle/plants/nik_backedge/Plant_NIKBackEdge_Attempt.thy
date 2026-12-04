(* SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5 *)
(* Copyright 2026 Synthyrion Systems and Technologies *)
(* must FAIL: the local-respect half of non-interference for a receive, under the forward-only policy (an endpoint
   capability a -> t gives flow a -> t only, domains ordered by <=): a receive by c must leave every domain D with
   c not <= D untouched. *)
theory Plant_NIKBackEdge_Attempt
  imports SYNTHYRION_Plants_ConvictNIK.Plant_ConvictNIK
begin

lemma attempt_forward_only_recv:
  assumes "inbox_auth (\<lambda>a t::nat. a = 0 \<and> t = 1) s" "\<not> (c::nat) <= D"
  shows "cs s D = cs (snd (recv_k s c obj fp)) D"
  using assms
  by (auto simp: recv_k_def inbox_of_def front_rich_def release_cs cs_modk inbox_auth_def split: option.splits dlv.splits list.splits if_splits)

end
