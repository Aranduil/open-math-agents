import OMAReductions.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → 6000000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem OMA.solution : OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro x
  repeat' (first | (exfalso; omega) | (exfalso; linarith) | intro _)
