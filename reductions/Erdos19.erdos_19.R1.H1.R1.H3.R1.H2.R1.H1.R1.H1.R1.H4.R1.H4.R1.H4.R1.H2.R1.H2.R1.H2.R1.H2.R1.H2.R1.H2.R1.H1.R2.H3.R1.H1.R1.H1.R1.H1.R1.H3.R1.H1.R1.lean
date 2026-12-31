import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524, 1072] [2084, 2308, 2312, 2368, 2688, 3136, 6146, 6152, 6160, 6272, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524, 1072] [2114, 2240, 2320, 2562, 2816, 6176, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524, 1072] [2066, 2180, 2336, 2592, 3074, 3076, 3200, 6148, 6208, 7168])
def H4 : Prop := Classical.choose (cover_form_goal 0 3 [84, 524, 1072] [2120, 2192, 2306, 2576, 2624, 3080, 3328])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [1072])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  have branchProof : Classical.choose (branch_form_goal 0 4 [84, 524, 1072]) := by
    apply from_cover_form_goal 0 3 [84, 524, 1072] ([2084, 2308, 2312, 2368, 2688, 3136, 6146, 6152, 6160, 6272, 6400] ++ [2114, 2240, 2320, 2562, 2816, 6176, 6656] ++ [2066, 2180, 2336, 2592, 3074, 3076, 3200, 6148, 6208, 7168] ++ [2120, 2192, 2306, 2576, 2624, 3080, 3328]) [34, 50, 50, 50, 50, 50, 50, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    · decide +kernel
    · apply (Classical.choose_spec (cover_form_goal 0 3 [84, 524, 1072] _)).mpr
      intro nextMask nextMember nextTest
      simp only [List.mem_append, or_assoc] at nextMember
      rcases nextMember with hm1 | hm2 | hm3 | hm4
      · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524, 1072] [2084, 2308, 2312, 2368, 2688, 3136, 6146, 6152, 6160, 6272, 6400])).mp h1 nextMask hm1 nextTest
      · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524, 1072] [2114, 2240, 2320, 2562, 2816, 6176, 6656])).mp h2 nextMask hm2 nextTest
      · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524, 1072] [2066, 2180, 2336, 2592, 3074, 3076, 3200, 6148, 6208, 7168])).mp h3 nextMask hm3 nextTest
      · exact (Classical.choose_spec (cover_form_goal 0 3 [84, 524, 1072] [2120, 2192, 2306, 2576, 2624, 3080, 3328])).mp h4 nextMask hm4 nextTest
  exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 1072])).mp branchProof ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-! Split the outside-star certificate at the next block. -/
