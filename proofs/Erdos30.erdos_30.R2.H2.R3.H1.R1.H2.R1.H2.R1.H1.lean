import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R3.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R3.H1.R1.H2.R1.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (η : ℝ), η < 0 → 0 < η → 21 / 40 ≤ η → ∃ K : ℕ, ∀ n ≥ K,     ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ η ≤ q

-- The hypotheses eta < 0 and 0 < eta cannot both hold, so H1 is vacuously true:
-- the reduction splits on eta < 0 while 0 < eta is already assumed, leaving this case empty.
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro eta hneg hpos _
  exfalso
  linarith

