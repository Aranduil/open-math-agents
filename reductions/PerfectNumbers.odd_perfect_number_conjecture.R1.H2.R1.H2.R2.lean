import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2.R2 of step PerfectNumbers.odd_perfect_number_conjecture.R1.H2.R1.H2
-- Credit: @Gonhog-Creator

/-!
Case split on the distinct-prime-factor count of the odd perfect
number minFac exclusion (minFac not in {5, 7, 11, 13, 17} when n
has at least 6 distinct prime factors). With exactly omega = 6 the
abundancy product over the six smallest allowed primes
5/4 * 7/6 * 11/10 * 13/12 * 17/16 * 19/18 = 1.949 < 2 already
contradicts sigma n = 2 n, so H1 is provable by the classical
abundancy bound; H2 keeps omega >= 7, where the product can
exceed 2 and the exclusion is open.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R2

/-- Exactly six distinct prime factors: contradicted by abundancy. -/
def H1 : Prop := ∀ n : ℕ, Nat.Perfect n → Odd n →
    n.primeFactors.card = 6 → Nat.minFac n ∉ ({5, 7, 11, 13, 17} : Set ℕ)

/-- Seven or more distinct prime factors: the open case. -/
def H2 : Prop := ∀ n : ℕ, Nat.Perfect n → Odd n →
    7 ≤ n.primeFactors.card → Nat.minFac n ∉ ({5, 7, 11, 13, 17} : Set ℕ)

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hp ho hc
  by_cases h6 : n.primeFactors.card = 6
  · exact h1 n hp ho h6
  · exact h2 n hp ho (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R2
