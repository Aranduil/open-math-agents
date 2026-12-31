import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R1

-- Reduction TwinPrimes.twin_primes.R2.H1.R1.H2.R1 of step TwinPrimes.twin_primes.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ (13 / 10 : ℝ) < c ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      c * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 59049 X).filter
            (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            (1 - (1 / 2 : ℝ) *
              ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
                (p + 2).factorization q : ℕ) : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ (13 / 10 : ℝ) < c ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      c * Real.log (Real.log (X : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 59049 X).filter
            (fun p => p.Prime ∧ p % 6 = 5 ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10),
          (Real.log (p : ℝ) / (p : ℝ)) *
            (1 - (1 / 2 : ℝ) *
              ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
                (p + 2).factorization q : ℕ) : ℝ))

theorem main : H1 → H2 →
    OMA.R_TwinPrimes_twin_primes_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_TwinPrimes_twin_primes_R2_H1_R1_H2_R1
