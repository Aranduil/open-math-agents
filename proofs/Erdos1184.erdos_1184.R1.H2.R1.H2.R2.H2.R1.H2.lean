import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H2_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro ρ hgt h
  exact False.elim ((not_lt_of_ge h.apply_one.le) hgt)
