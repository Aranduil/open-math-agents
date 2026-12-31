import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N heven hodd
  exact False.elim (hodd heven)
