import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1

-- Step Irrational.irrational_eulerMascheroniConstant.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Irrational.irrational_eulerMascheroniConstant.R2.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (M : ℕ), M % 2 = 0 → M % 2 ≠ 0 → ∃ n : ℕ, M ≤ n ∧     ∀ z : ℤ, let N := 16 * n.factorial              (1 : ℚ) / 8 ≤ |(n.factorial : ℚ) * (2 * harmonic N - harmonic (N ^ 2)) - z|

theorem OMA.solution : OMA.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1.H1 := by
  intro x
  intros
  exfalso
  omega

