import OMAReductions.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R3.H1.R1.H1.R1.H2.R1
-- Credit: @doncan-orozco
-- H1 := ∀ (η : ℝ), η < 0 → 0 < η → 0 < η → η < 21 / 40 → ∃ K : ℕ, ∀ n ≥ K,     ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ η ≤ q

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro η h1 h2
  exfalso
  linarith

