import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ r : ℕ, 300 < r → r ≤ 600 → (2626 ≤ r ∧ r ≤ 490000 ∧ r.Prime ∧ r≠137089) → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →     223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →     5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     3 ≤ S.card → S.card ≤ 17 → r∈S → padicValNat 2 n % 128 = 64 →     ¬ 274177 ^ 2 ∣ n → 137089 ^ 2 ∣ n → 67280421310721^8 ∣ n →     n.factorization 137089 % 4 ≠ 2 →     n.factorization 137089 % 8 ≠ 4 →     n.factorization 137089 % 32 ≠ 16 →     n.factorization 137089 % 256 ≠ 128 →     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro r _ hr hcond
  exact absurd hcond.1 (by omega)

