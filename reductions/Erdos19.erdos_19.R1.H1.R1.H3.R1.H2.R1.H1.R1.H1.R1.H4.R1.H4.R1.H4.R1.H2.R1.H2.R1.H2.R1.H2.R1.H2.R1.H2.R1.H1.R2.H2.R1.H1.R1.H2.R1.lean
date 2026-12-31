import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [1060, 1216, 2068, 2592, 3076])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [832, 2084, 2116, 2624, 3104])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [704, 1092, 1344, 2240])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [530])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [524, 530] ([1060, 1216, 2068, 2592, 3076] ++ [832, 2084, 2116, 2624, 3104] ++ [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168] ++ [704, 1092, 1344, 2240])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] ([1060, 1216, 2068, 2592, 3076] ++ [832, 2084, 2116, 2624, 3104] ++ [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168] ++ [704, 1092, 1344, 2240]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1060, 1216, 2068, 2592, 3076])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [832, 2084, 2116, 2624, 3104])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [704, 1092, 1344, 2240])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [524, 530] ([1060, 1216, 2068, 2592, 3076] ++ [832, 2084, 2116, 2624, 3104] ++ [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168] ++ [704, 1092, 1344, 2240])
    [0, 4, 0, 0, 0, 24, 0, 0, 24, 24, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 24, 0, 0, 24, 24, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 4, 4, 0, 0, 24, 24, 0, 0, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 4, 4, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [524, 530])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
