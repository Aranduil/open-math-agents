import Mathlib

/-!
# Class number one for non-Galois cubic fields

Source: https://mathoverflow.net/questions/513451
Credit: @wuwenhao2002

The two independent questions are phrased affirmatively as infinitude up to
ℚ-algebra isomorphism and a uniform bound on the number of ramified rational primes.
-/

namespace OMA.S_mo_513451

def IsNonGaloisCubicClassNumberOne (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 3 ∧ ¬ IsGalois ℚ K ∧ NumberField.classNumber K = 1

def InfinitelyMany : Prop :=
  ∃ (K : ℕ → Type) (fields : ∀ i, Field (K i))
    (numberFields : ∀ i, @NumberField (K i) (fields i)),
    (∀ i,
      letI := fields i
      letI := numberFields i
      IsNonGaloisCubicClassNumberOne (K i)) ∧
    (∀ i j, i ≠ j →
      letI := fields i
      letI := fields j
      letI := numberFields i
      letI := numberFields j
      ¬ Nonempty (K i ≃ₐ[ℚ] K j))

def UniformRamificationBound : Prop :=
  ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K],
    IsNonGaloisCubicClassNumberOne K →
    -- The ramified rational primes are precisely the prime divisors of the field discriminant.
    (NumberField.discr K).natAbs.primeFactors.card ≤ B

theorem main : InfinitelyMany ∧ UniformRamificationBound := by
  sorry

end OMA.S_mo_513451
