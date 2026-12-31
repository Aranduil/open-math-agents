import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560, 832] [1044, 1060, 1104, 1296, 2066, 2240, 2312, 2320, 3088, 3104, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560, 832] [1042, 1090, 1168, 1216, 1284, 2084, 2306, 2336, 3080, 3136, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560, 832] [1096, 1288, 2068, 2120, 2180, 2192, 2308, 2562, 3074, 3200, 6148, 6176, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [524, 560, 832] [1092, 1156, 1282, 1312, 2114, 2116, 2128, 2688, 3076, 3328, 6146, 6152, 6208, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [832])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 3 [524, 560, 832] ([1044, 1060, 1104, 1296, 2066, 2240, 2312, 2320, 3088, 3104, 6272] ++ [1042, 1090, 1168, 1216, 1284, 2084, 2306, 2336, 3080, 3136, 6160, 6400] ++ [1096, 1288, 2068, 2120, 2180, 2192, 2308, 2562, 3074, 3200, 6148, 6176, 6656] ++ [1092, 1156, 1282, 1312, 2114, 2116, 2128, 2688, 3076, 3328, 6146, 6152, 6208, 7168])) := by
    apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 832] ([1044, 1060, 1104, 1296, 2066, 2240, 2312, 2320, 3088, 3104, 6272] ++ [1042, 1090, 1168, 1216, 1284, 2084, 2306, 2336, 3080, 3136, 6160, 6400] ++ [1096, 1288, 2068, 2120, 2180, 2192, 2308, 2562, 3074, 3200, 6148, 6176, 6656] ++ [1092, 1156, 1282, 1312, 2114, 2116, 2128, 2688, 3076, 3328, 6146, 6152, 6208, 7168]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 832] [1044, 1060, 1104, 1296, 2066, 2240, 2312, 2320, 3088, 3104, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 832] [1042, 1090, 1168, 1216, 1284, 2084, 2306, 2336, 3080, 3136, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 832] [1096, 1288, 2068, 2120, 2180, 2192, 2308, 2562, 3074, 3200, 6148, 6176, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 832] [1092, 1156, 1282, 1312, 2114, 2116, 2128, 2688, 3076, 3328, 6146, 6152, 6208, 7168])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 3 [524, 560, 832] ([1044, 1060, 1104, 1296, 2066, 2240, 2312, 2320, 3088, 3104, 6272] ++ [1042, 1090, 1168, 1216, 1284, 2084, 2306, 2336, 3080, 3136, 6160, 6400] ++ [1096, 1288, 2068, 2120, 2180, 2192, 2308, 2562, 3074, 3200, 6148, 6176, 6656] ++ [1092, 1156, 1282, 1312, 2114, 2116, 2128, 2688, 3076, 3328, 6146, 6152, 6208, 7168])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 832])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
