import OMAReductions.R_oeis_a243700_R1_H3_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_oeis_a243700_R1_H3_R1.H2 := by
  intro a h ha
  have h0 : a 0 = 0 := ha.1.1
  exfalso
  omega
