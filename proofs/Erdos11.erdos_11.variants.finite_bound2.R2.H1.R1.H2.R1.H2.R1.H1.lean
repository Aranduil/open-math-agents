import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu _ hl
  exact False.elim ((by decide : ¬ (2 ^ 34 : ℕ) ≤ 600) (Nat.le_trans hl hu))
