import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2_H1_R1_H3_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_Erdos11_erdos_11_R1_H1_R2_H1_R1_H3_R1.H1 := by
  intro S h₂ hall
  have hb : 1048576 < 2 := (hall 2 h₂).2.1
  exact False.elim ((by decide : ¬ (1048576 < 2)) hb)
