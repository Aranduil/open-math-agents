import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → Erdos1052.IsUnitaryPerfect n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     48 ≤ padicValNat 2 n →     ∃ z ∈ S, z < 2^76

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _ _ _ h48
  have hdvd : 2 ^ 48 ∣ n := dvd_trans (Nat.pow_dvd_pow 2 h48) pow_padicValNat_dvd
  have hle : 2 ^ 48 ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hpow : 2 ^ 10 ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by decide)
  have hbig : 600 < 2 ^ 10 := by decide
  omega
