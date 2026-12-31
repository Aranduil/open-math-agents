import OMAReductions.R_oeis_a234337_R1_H2_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74359b43ce4a0ae41e17a590635d906afa3ff9bd/reductions/oeis-a234337.R1.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_oeis_a234337_R1_H2_R1_H1_R1.H2 := by
  intro b lo _ bases
  rcases bases with rfl | rfl | rfl <;> omega
