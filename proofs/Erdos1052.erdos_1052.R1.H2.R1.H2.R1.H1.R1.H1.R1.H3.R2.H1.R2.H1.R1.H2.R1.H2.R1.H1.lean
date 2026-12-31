import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ r : ℕ, 300 < r → r ≤ 600 → r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →     (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →       ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →       (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧       ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →     16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →     31 ∣ n →     (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →     223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →     2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →     S.card ≤ 20 → r ∈ S →     r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n →     (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →     padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →     ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →     2 ≤ S.card → (∀ z ∈ S, 2626 ≤ z) → r ≠ 65537 →     padicValNat 2 n ≤ A

-- Source: proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H2.R1.H1.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r _ hr600 _
  refine ⟨0, ?_⟩
  intro _ _ _ S
  intros
  have hr : r ∈ S := by assumption
  have hmin : ∀ z ∈ S, 2626 ≤ z := by assumption
  exact False.elim ((by decide : ¬ 2626 ≤ 600) ((hmin r hr).trans hr600))
