import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H3_R1_H1_R1

theorem OMA.solution :
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro G _ _ _ a b c hle ha hb hc hcard _ _
  have h1 : 8 ≤ 2 ^ a := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h2 : 3 ≤ 3 ^ b := by
    calc (3 : ℕ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h3 : 5 ≤ 5 ^ c := by
    calc (5 : ℕ) = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have h120 : 120 ≤ Nat.card G := by
    rw [hcard]
    calc (120 : ℕ) = 8 * 3 * 5 := by norm_num
      _ ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [Nat.card_eq_fintype_card] at h120
  omega
