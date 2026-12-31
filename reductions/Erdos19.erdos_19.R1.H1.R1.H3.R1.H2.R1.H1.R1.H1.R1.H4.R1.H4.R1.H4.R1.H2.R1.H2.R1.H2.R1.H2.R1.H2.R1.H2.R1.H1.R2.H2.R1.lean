import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [524] [530, 560, 1044, 1060, 2120, 2562, 2624])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [524] [592, 1344, 2066, 2096, 2116])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [524] [704, 1096, 1104, 2068, 2084, 2128, 2240])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [524] [832, 1042, 1072, 1092, 1216, 2114, 2368, 2576, 2592, 3074, 3076, 3080, 3088, 3104, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6656, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 6 [] [524])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 5 [524] ([530, 560, 1044, 1060, 2120, 2562, 2624] ++ [592, 1344, 2066, 2096, 2116] ++ [704, 1096, 1104, 2068, 2084, 2128, 2240] ++ [832, 1042, 1072, 1092, 1216, 2114, 2368, 2576, 2592, 3074, 3076, 3080, 3088, 3104, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6656, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 5 [524] ([530, 560, 1044, 1060, 2120, 2562, 2624] ++ [592, 1344, 2066, 2096, 2116] ++ [704, 1096, 1104, 2068, 2084, 2128, 2240] ++ [832, 1042, 1072, 1092, 1216, 2114, 2368, 2576, 2592, 3074, 3076, 3080, 3088, 3104, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6656, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 5 [524] [530, 560, 1044, 1060, 2120, 2562, 2624])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [524] [592, 1344, 2066, 2096, 2116])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [524] [704, 1096, 1104, 2068, 2084, 2128, 2240])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [524] [832, 1042, 1072, 1092, 1216, 2114, 2368, 2576, 2592, 3074, 3076, 3080, 3088, 3104, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6656, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 5 [524] ([530, 560, 1044, 1060, 2120, 2562, 2624] ++ [592, 1344, 2066, 2096, 2116] ++ [704, 1096, 1104, 2068, 2084, 2128, 2240] ++ [832, 1042, 1072, 1092, 1216, 2114, 2368, 2576, 2592, 3074, 3076, 3080, 3088, 3104, 3136, 6146, 6148, 6152, 6160, 6176, 6208, 6656, 7168])
    [0, 0, 32, 0, 4, 0, 4, 4, 4, 0, 0, 0, 0, 0, 34, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 6 [524])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1
