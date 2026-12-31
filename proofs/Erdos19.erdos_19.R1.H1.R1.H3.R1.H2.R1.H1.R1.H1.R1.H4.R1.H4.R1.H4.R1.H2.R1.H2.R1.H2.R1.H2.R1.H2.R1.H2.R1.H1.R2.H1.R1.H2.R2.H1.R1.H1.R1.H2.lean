import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1

open E19OutsideBoundedTree

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [6656])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,6656])).mp
    (from_cover_form_goal 0 4 [52,6656] [] [] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,6656] [])).mpr
  intro m hm hz
  exact (List.not_mem_nil hm).elim

/-! Erdős 19 degree-five star branch. -/
