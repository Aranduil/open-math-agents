import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2096, 4114, 4116, 4132, 4144, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6208, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2128, 2240])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2066, 2368, 2592])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2562, 2576, 2624])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 6 [] [2060])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 5 [2060] ([2096, 4114, 4116, 4132, 4144, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6208, 6656] ++ [2128, 2240] ++ [2066, 2368, 2592] ++ [2562, 2576, 2624])) := by
    apply (Classical.choose_spec (cover_form_goal 0 5 [2060] ([2096, 4114, 4116, 4132, 4144, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6208, 6656] ++ [2128, 2240] ++ [2066, 2368, 2592] ++ [2562, 2576, 2624]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2096, 4114, 4116, 4132, 4144, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6208, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2128, 2240])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2066, 2368, 2592])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2562, 2576, 2624])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 5 [2060] ([2096, 4114, 4116, 4132, 4144, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6208, 6656] ++ [2128, 2240] ++ [2066, 2368, 2592] ++ [2562, 2576, 2624])
    [0, 0, 32, 0, 4, 0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 33, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 4, 4, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 6 [2060])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1
