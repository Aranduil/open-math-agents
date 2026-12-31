import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [532, 2084] [2114, 2368, 2688, 3074, 3088, 4162, 4168, 4288, 4640, 4864])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [532, 2084] [2120, 2312, 2562, 2816, 3328, 4144, 4228, 4240, 4360, 4368, 4616, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [532, 2084] [2192, 2240, 2306, 2568, 3136, 4356, 4384, 4416, 4672, 7168])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [532, 2084] [2128, 2320, 2624, 3080, 3200, 4164, 4176, 4354, 4610, 4736])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [532] [2084])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [532, 2084] ([2114, 2368, 2688, 3074, 3088, 4162, 4168, 4288, 4640, 4864] ++ [2120, 2312, 2562, 2816, 3328, 4144, 4228, 4240, 4360, 4368, 4616, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 6656] ++ [2192, 2240, 2306, 2568, 3136, 4356, 4384, 4416, 4672, 7168] ++ [2128, 2320, 2624, 3080, 3200, 4164, 4176, 4354, 4610, 4736])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [532, 2084] ([2114, 2368, 2688, 3074, 3088, 4162, 4168, 4288, 4640, 4864] ++ [2120, 2312, 2562, 2816, 3328, 4144, 4228, 4240, 4360, 4368, 4616, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 6656] ++ [2192, 2240, 2306, 2568, 3136, 4356, 4384, 4416, 4672, 7168] ++ [2128, 2320, 2624, 3080, 3200, 4164, 4176, 4354, 4610, 4736]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 2084] [2114, 2368, 2688, 3074, 3088, 4162, 4168, 4288, 4640, 4864])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 2084] [2120, 2312, 2562, 2816, 3328, 4144, 4228, 4240, 4360, 4368, 4616, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 2084] [2192, 2240, 2306, 2568, 3136, 4356, 4384, 4416, 4672, 7168])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 2084] [2128, 2320, 2624, 3080, 3200, 4164, 4176, 4354, 4610, 4736])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [532, 2084] ([2114, 2368, 2688, 3074, 3088, 4162, 4168, 4288, 4640, 4864] ++ [2120, 2312, 2562, 2816, 3328, 4144, 4228, 4240, 4360, 4368, 4616, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 6656] ++ [2192, 2240, 2306, 2568, 3136, 4356, 4384, 4416, 4672, 7168] ++ [2128, 2320, 2624, 3080, 3200, 4164, 4176, 4354, 4610, 4736])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [532, 2084])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H1_R1
