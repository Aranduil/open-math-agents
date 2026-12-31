import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/764fef0b73b46d9b1e21cc11e444711c83b9097e/reductions/LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R1.H2.R2.H2.R1.lean

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro V _ _ G _ _ v c empty
  exact (empty ⟨v⟩).elim
