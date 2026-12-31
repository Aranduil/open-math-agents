import OMAStatements.S_hardy_littlewood_affine_linear_primes

-- Reduction hardy-littlewood-affine-linear-primes.R1 of Generalized Hardy-Littlewood conjecture for affine-linear forms in primes
-- Credit: @adavidzh

namespace OMA.R_hardy_littlewood_affine_linear_primes_R1
open OMA.S_hardy_littlewood_affine_linear_primes

/-- First half. -/
def H1 : Prop :=
  ∀ (d t : ℕ), d % 2 = 0 → 1 ≤ d → 1 ≤ t →
    ∀ (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ), (∀ i, a i ≠ 0) →
      Function.Injective (fun i => (a i, b i)) →
      ∀ K : Set (Fin d → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
        Admissible a b K →
        ∃ S : ℝ,
          Filter.Tendsto (fun X : ℕ => ∏ p ∈ Nat.primesBelow X, localFactor a b p)
            Filter.atTop (nhds S) ∧
          Filter.Tendsto
            (fun N : ℕ => (primePointCount a b K N : ℝ) /
              (S * (MeasureTheory.volume (archimedeanRegion a K)).toReal * (N : ℝ) ^ d /
                Real.log (N : ℝ) ^ t))
            Filter.atTop (nhds 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d t : ℕ), d % 2 ≠ 0 → 1 ≤ d → 1 ≤ t →
    ∀ (a : Fin t → Fin d → ℤ) (b : Fin t → ℤ), (∀ i, a i ≠ 0) →
      Function.Injective (fun i => (a i, b i)) →
      ∀ K : Set (Fin d → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
        Admissible a b K →
        ∃ S : ℝ,
          Filter.Tendsto (fun X : ℕ => ∏ p ∈ Nat.primesBelow X, localFactor a b p)
            Filter.atTop (nhds S) ∧
          Filter.Tendsto
            (fun N : ℕ => (primePointCount a b K N : ℝ) /
              (S * (MeasureTheory.volume (archimedeanRegion a K)).toReal * (N : ℝ) ^ d /
                Real.log (N : ℝ) ^ t))
            Filter.atTop (nhds 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_hardy_littlewood_affine_linear_primes.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d t
  by_cases hc : d % 2 = 0
  · exact @h1 d t hc
  · exact @h2 d t hc

end OMA.R_hardy_littlewood_affine_linear_primes_R1
