import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [84, 2060] [2096, 2368, 2624, 2816, 4114, 4132, 4144, 4168, 4416, 4616, 6146, 6208, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [84, 2060] [2240, 2320, 2336, 4240, 4288, 4360, 4368, 4612, 4640])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [84, 2060] [2066, 2192, 2576, 2688, 4624, 4736, 4864, 6160, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [84, 2060] [2306, 2562, 2592, 4228, 4354, 4356, 4384, 4610, 4672, 6176, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [84] [2060])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [84, 2060] ([2096, 2368, 2624, 2816, 4114, 4132, 4144, 4168, 4416, 4616, 6146, 6208, 6656] ++ [2240, 2320, 2336, 4240, 4288, 4360, 4368, 4612, 4640] ++ [2066, 2192, 2576, 2688, 4624, 4736, 4864, 6160, 6272] ++ [2306, 2562, 2592, 4228, 4354, 4356, 4384, 4610, 4672, 6176, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [84, 2060] ([2096, 2368, 2624, 2816, 4114, 4132, 4144, 4168, 4416, 4616, 6146, 6208, 6656] ++ [2240, 2320, 2336, 4240, 4288, 4360, 4368, 4612, 4640] ++ [2066, 2192, 2576, 2688, 4624, 4736, 4864, 6160, 6272] ++ [2306, 2562, 2592, 4228, 4354, 4356, 4384, 4610, 4672, 6176, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 2060] [2096, 2368, 2624, 2816, 4114, 4132, 4144, 4168, 4416, 4616, 6146, 6208, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 2060] [2240, 2320, 2336, 4240, 4288, 4360, 4368, 4612, 4640])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 2060] [2066, 2192, 2576, 2688, 4624, 4736, 4864, 6160, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 2060] [2306, 2562, 2592, 4228, 4354, 4356, 4384, 4610, 4672, 6176, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [84, 2060] ([2096, 2368, 2624, 2816, 4114, 4132, 4144, 4168, 4416, 4616, 6146, 6208, 6656] ++ [2240, 2320, 2336, 4240, 4288, 4360, 4368, 4612, 4640] ++ [2066, 2192, 2576, 2688, 4624, 4736, 4864, 6160, 6272] ++ [2306, 2562, 2592, 4228, 4354, 4356, 4384, 4610, 4672, 6176, 6400])
    [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [84, 2060])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H4_R1_H2_R1
