import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H2.R1.H2.R1
-- Credit: @Falcury
-- H1 := ∀ u : ℕ, 300 < u → u ≤ 600 → Odd u → 1 < u →     (u + 6).totient = u.totient + 12 →     σ 1 (u + 6) = σ 1 u + 4 →     2 ≤ u.primeFactorsList.length →     2 ≤ (u + 6).primeFactorsList.length →     (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →     1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →     (u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 →     1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →     (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →     False

open scoped ArithmeticFunction.sigma

-- Neither the totient jump nor the factorization restrictions are needed.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem noJump :
    ∀ i : Fin 150, let u := 301 + 2 * i.val
                   σ 1 (u + 6) ≠ σ 1 u + 4 := by
  decide +kernel

private theorem exclude (u : ℕ) (lo : 300 < u) (hi : u ≤ 600) (hu : Odd u) :
    σ 1 (u + 6) ≠ σ 1 u + 4 := by
  obtain ⟨k, hk⟩ := hu
  let i : Fin 150 := ⟨k - 150, by omega⟩
  have he : u = 301 + 2 * i.val := by simp only [i]; omega
  rw [he]
  exact noJump i

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u lo hi hu _ _ hσ
  exact (exclude u lo hi hu hσ).elim
