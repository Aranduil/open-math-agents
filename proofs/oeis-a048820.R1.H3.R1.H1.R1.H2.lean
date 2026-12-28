import OMAReductions.R_oeis_a048820_R1_H3_R1_H1_R1

-- Credit: @Genbox

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R1_H1_R1.H2 := by
  intro f hgt hf
  have he : f 1 = 1 := hf.2.2.1
  exact False.elim ((not_lt_of_ge he.le) hgt)
