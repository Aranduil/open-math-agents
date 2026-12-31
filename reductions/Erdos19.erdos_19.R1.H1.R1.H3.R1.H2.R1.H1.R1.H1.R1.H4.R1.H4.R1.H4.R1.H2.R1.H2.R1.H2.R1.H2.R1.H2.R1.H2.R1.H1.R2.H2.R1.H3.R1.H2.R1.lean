import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 704] [1044, 2066, 2120, 2128, 2320, 3074, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 704] [1072, 1092, 2068, 2096, 2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 704] [1096, 1168, 1296, 2084, 2562, 3080])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 704] [1042, 1060, 1104, 2116, 2192])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [704])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [524, 704] ([1044, 2066, 2120, 2128, 2320, 3074, 7168] ++ [1072, 1092, 2068, 2096, 2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656] ++ [1096, 1168, 1296, 2084, 2562, 3080] ++ [1042, 1060, 1104, 2116, 2192])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] ([1044, 2066, 2120, 2128, 2320, 3074, 7168] ++ [1072, 1092, 2068, 2096, 2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656] ++ [1096, 1168, 1296, 2084, 2562, 3080] ++ [1042, 1060, 1104, 2116, 2192]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1044, 2066, 2120, 2128, 2320, 3074, 7168])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1072, 1092, 2068, 2096, 2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1096, 1168, 1296, 2084, 2562, 3080])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1042, 1060, 1104, 2116, 2192])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [524, 704] ([1044, 2066, 2120, 2128, 2320, 3074, 7168] ++ [1072, 1092, 2068, 2096, 2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656] ++ [1096, 1168, 1296, 2084, 2562, 3080] ++ [1042, 1060, 1104, 2116, 2192])
    [4, 4, 64, 0, 0, 0, 0, 64, 0, 0, 0, 64, 0, 64, 64, 64, 0, 64, 64, 0, 0, 0, 0, 64, 0, 0, 0, 64, 0, 64, 64, 64, 0, 64, 64, 0, 0, 64, 64, 0, 0, 0, 0, 64, 64, 64, 64, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 64, 64, 64, 64, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [524, 704])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
