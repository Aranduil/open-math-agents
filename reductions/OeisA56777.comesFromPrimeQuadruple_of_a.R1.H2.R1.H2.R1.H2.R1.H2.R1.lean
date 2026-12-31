import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u r s j d : ℕ, 600 < u → u ≤ 1200 → Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    False

def H2 : Prop :=
  ∀ u r s j d : ℕ, 1200 < u → Odd u → 1 < u →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → u + 6 = r ^ (2 * j) * s ^ d →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ (u.primeFactors.filter fun q => Odd (u.factorization q)).card →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u r s j d hlo
  by_cases h : u ≤ 1200
  · exact h1 u r s j d hlo h
  · exact h2 u r s j d (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H2_R1
