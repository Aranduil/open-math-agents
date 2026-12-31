import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → 2 ^ 34 ≤ n → n < 2 ^ 50 → 3 ∣ n →     ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hUpper _ hLower
  exact False.elim ((by decide : ¬ (2 ^ 34 ≤ (1200 : ℕ))) (Nat.le_trans hLower hUpper))
