import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean (@damred, adapted from the case r ≤ 300)
-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean (@adammcarter, adm_ge_2100)
-- H1 := ∀ r : ℕ, 300 < r → r ≤ 600 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →       ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →       (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →       ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →       4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →       (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →         ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →         (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧         ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →       16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →       (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →         q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →       223 ∣ n → 991 ∣ n → 1783 ∣ n → 64 ≤ padicValNat 2 n →       2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →       r ∣ 2 ^ padicValNat 2 n + 1 →       padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n →       67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →       8 ∣ n.factorization 67280421310721 →       n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →       Even (n.factorization 274177) → 274177 ∈ S → n.factorization 274177 % 32 ≠ 16 →       n.factorization 274177 % 64 ≠ 32 → n.factorization 274177 % 128 ≠ 64 →       3 ≤ S.card → (14081 ≤ r → 4 ≤ S.card) →       n.factorization 274177 % 16 = 8 → padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r _ hmax
  refine ⟨0, ?_⟩
  intro n _ _ S hm hs hp
  intros
  have hr : r ∈ S := by assumption
  have hmin : 2100 ≤ r :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (N := S)
      (fun z hz => ⟨((hm z).1 hz).1, hs z hz⟩) hp r hr
  exact absurd (hmin.trans hmax) (by decide)

