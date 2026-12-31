import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →     n.factorization 3 = 5 → (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →     n.factorization 29 = 2 ∧ 6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card ∧       (61^2 ∣ n → 4 ∣ padicValNat 2 n → 32 ≤ padicValNat 2 n)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ h24 _ _
  have hdvd : 2 ^ 24 ∣ n := (Nat.pow_dvd_pow 2 h24).trans pow_padicValNat_dvd
  have hle : 2 ^ 24 ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hbig : 600 < 2 ^ 10 := by decide
  have hpow : 2 ^ 10 ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

