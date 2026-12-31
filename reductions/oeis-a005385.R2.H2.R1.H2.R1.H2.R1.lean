import OMAReductions.R_oeis_a005385_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a005385_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a005385

def H1 : Prop :=
  ∀ p r : ℕ, 600 < p → p ≤ 1200 → 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →
    (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

def H2 : Prop :=
  ∀ p r : ℕ, 1200 < p → 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →
    (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

theorem main : H1 → H2 → OMA.R_oeis_a005385_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p r hlo
  by_cases h : p ≤ 1200
  · exact h1 p r hlo h
  · exact h2 p r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005385_R2_H2_R1_H2_R1_H2_R1
