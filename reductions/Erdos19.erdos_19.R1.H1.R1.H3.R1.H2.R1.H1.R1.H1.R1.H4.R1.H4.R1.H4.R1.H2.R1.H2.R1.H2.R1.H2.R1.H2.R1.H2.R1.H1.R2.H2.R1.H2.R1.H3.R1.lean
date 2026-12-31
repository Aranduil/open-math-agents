import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 2066] [2084, 3076, 3104, 4144, 4416, 4640, 7168])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 2066] [2116, 2368, 3136, 4168, 4288, 4672])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 2066] [2120, 2592, 4132, 4164, 4176, 4624, 5124, 5136, 5184, 6152, 6208])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 2066] [2240, 2624, 3080, 4116, 4162, 4610, 5122, 5128, 5152, 6148, 6176, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [2066])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [524, 2066] ([2084, 3076, 3104, 4144, 4416, 4640, 7168] ++ [2116, 2368, 3136, 4168, 4288, 4672] ++ [2120, 2592, 4132, 4164, 4176, 4624, 5124, 5136, 5184, 6152, 6208] ++ [2240, 2624, 3080, 4116, 4162, 4610, 5122, 5128, 5152, 6148, 6176, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [524, 2066] ([2084, 3076, 3104, 4144, 4416, 4640, 7168] ++ [2116, 2368, 3136, 4168, 4288, 4672] ++ [2120, 2592, 4132, 4164, 4176, 4624, 5124, 5136, 5184, 6152, 6208] ++ [2240, 2624, 3080, 4116, 4162, 4610, 5122, 5128, 5152, 6148, 6176, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 2066] [2084, 3076, 3104, 4144, 4416, 4640, 7168])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 2066] [2116, 2368, 3136, 4168, 4288, 4672])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 2066] [2120, 2592, 4132, 4164, 4176, 4624, 5124, 5136, 5184, 6152, 6208])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 2066] [2240, 2624, 3080, 4116, 4162, 4610, 5122, 5128, 5152, 6148, 6176, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [524, 2066] ([2084, 3076, 3104, 4144, 4416, 4640, 7168] ++ [2116, 2368, 3136, 4168, 4288, 4672] ++ [2120, 2592, 4132, 4164, 4176, 4624, 5124, 5136, 5184, 6152, 6208] ++ [2240, 2624, 3080, 4116, 4162, 4610, 5122, 5128, 5152, 6148, 6176, 6656])
    [0, 0, 0, 4, 0, 4, 4, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 4, 4, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [524, 2066])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H3_R1
