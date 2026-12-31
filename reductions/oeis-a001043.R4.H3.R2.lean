import OMAReductions.R_oeis_a001043_R4

-- Reduction oeis-a001043.R4.H3.R2 of step oeis-a001043.R4.H3
-- Credit: @Gonhog-Creator

/-!
Case split at m = 3 of the odd-denominator prime-block-expansion
claim (Egyptian expansions of c/d <= 1 with denominators that are
sums of m consecutive primes, all odd when the block avoids 2).
H1 isolates the canonical smallest instance m = 3 - sums of three
consecutive primes, the most studied case. H2 retains all odd m >= 5.
-/

namespace OMA.R_oeis_a001043_R4_H3_R2

open OMA.S_oeis_a001043

/-- The canonical m = 3 case. -/
def H1 : Prop := ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    ((c : ℚ) / (d : ℚ)) ≤ 1 → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

/-- All remaining odd m >= 5. -/
def H2 : Prop := ∀ m : ℕ, 5 ≤ m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    ((c : ℚ) / (d : ℚ)) ≤ 1 → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4.H3 := by
  intro h1 h2 m hm hodd c d hc hd hodd_d hle
  by_cases hm3 : m = 3
  · subst hm3; exact h1 c d hc hd hodd_d hle
  · exact h2 m (by obtain ⟨j, hj⟩ := hodd; omega) hodd c d hc hd hodd_d hle

end OMA.R_oeis_a001043_R4_H3_R2
