import OMAReductions.R_TwinPrimes_twin_primes_R2_H3_R1

-- Reduction TwinPrimes.twin_primes.R2.H3.R1.H2.R1 of step TwinPrimes.twin_primes.R2.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (m : ℕ), m % 2 = 0 ∧ 0 < m ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let S := (Finset.Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      (((2 - (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)) / 4) *
        ((ArithmeticFunction.liouville (p + 2) : ℤ) : ℝ))) ≤
      (2 / 5 - 1 / (m : ℝ)) * Real.log (Real.log (X : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∃ (m : ℕ), m % 2 ≠ 0 ∧ 0 < m ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let S := (Finset.Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10)
    (∑ p ∈ S, (Real.log (p : ℝ) / (p : ℝ)) *
      (((2 - (((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length : ℝ)) / 4) *
        ((ArithmeticFunction.liouville (p + 2) : ℤ) : ℝ))) ≤
      (2 / 5 - 1 / (m : ℝ)) * Real.log (Real.log (X : ℝ))

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R2_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨m, _hc, hrest⟩
  exact ⟨m, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R2_H3_R1_H2_R1
