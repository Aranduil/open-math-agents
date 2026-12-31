import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1_H1_R1

-- Step aist-latin-square-imbalance-1-mod-3.R1.H2.R3.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R3.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, n ≤ 75 → n % 6 = 4 → 82 ≤ n →     ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hupper _ hlower
  omega
