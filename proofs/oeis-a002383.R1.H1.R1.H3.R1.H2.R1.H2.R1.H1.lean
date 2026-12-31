import OMAReductions.R_oeis_a002383_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a002383_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p b c q r _ hi _ lo
  exact False.elim ((show ¬ (1000000000000000 : ℕ) ≤ 1200 by decide) (lo.trans hi))
