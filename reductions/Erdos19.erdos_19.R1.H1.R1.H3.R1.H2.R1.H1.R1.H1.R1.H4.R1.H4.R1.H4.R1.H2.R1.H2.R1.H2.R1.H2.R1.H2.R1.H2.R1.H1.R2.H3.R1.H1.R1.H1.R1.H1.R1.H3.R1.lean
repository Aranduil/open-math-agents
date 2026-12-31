import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1

/-! Separate one small part of the outside-star certificate. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [84, 524] [1072])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [84, 524] [2084, 3080, 3088, 3200, 6146, 6152, 6208, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [1072, 2084, 3080, 3088, 3200, 6146, 6152, 6208, 6656])).mpr
  intro m hm ht
  have covered : ([1072, 2084, 3080, 3088, 3200, 6146, 6152, 6208, 6656] : List Nat).all (fun m => ([1072] ++ [2084, 3080, 3088, 3200, 6146, 6152, 6208, 6656]).contains m) = true := by decide +kernel
  have member := List.contains_iff_mem.mp (List.all_eq_true.mp covered m hm)
  rcases List.mem_append.mp member with hm1 | hm2
  · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [1072])).mp h1 m hm1 ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [2084, 3080, 3088, 3200, 6146, 6152, 6208, 6656])).mp h2 m hm2 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
