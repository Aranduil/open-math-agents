import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1_H2_R1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n r s j d : ℕ, 600 < n → n ≤ 1200 → Odd n → A n →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → n + 12 = r ^ (2 * j) * s ^ d →
    3 ≤ (n.primeFactors.filter fun q => Odd (n.factorization q)).card →
    False

def H2 : Prop :=
  ∀ n r s j d : ℕ, 1200 < n → Odd n → A n →
    r.Prime → s.Prime → r ≠ s → r % 4 = 3 → s % 8 = 3 →
    1 ≤ j → d % 4 = 1 → n + 12 = r ^ (2 * j) * s ^ d →
    3 ≤ (n.primeFactors.filter fun q => Odd (n.factorization q)).card →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n r s j d hlo
  by_cases h : n ≤ 1200
  · exact h1 n r s j d hlo h
  · exact h2 n r s j d (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1_H2_R1
