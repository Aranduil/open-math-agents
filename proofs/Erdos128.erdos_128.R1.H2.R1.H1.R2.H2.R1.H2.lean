import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e498e5ca764efb2e3f4c4499d6f12aaa1ee6bca3/reductions/Erdos128.erdos_128.R1.H2.R1.H1.R2.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro V _ G hempty _ _ _ _ hsmall _
  have hp : 0 < Fintype.card V := by
    simpa using hsmall ∅ (by simp)
  exact (hempty (Fintype.card_pos_iff.mp hp)).elim
