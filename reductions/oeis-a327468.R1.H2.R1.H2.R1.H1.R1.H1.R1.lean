import OMAReductions.R_oeis_a327468_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a327468_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k B : ℕ, k ≤ 75 → 3 ≤ k → ∃ m : ℕ, 0 < m ∧
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, B < p ∧ p < q) ∧
    ∀ r ∈ m.primeFactors, Odd r ∧
      r ∣ k ^ (m / r ^ m.factorization r) + (k - 1) ∧
      r ^ m.factorization r ∣ (k - 1) ^ (r - 1) - 1

def H2 : Prop :=
  ∀ k B : ℕ, 75 < k → k ≤ 150 → 3 ≤ k → ∃ m : ℕ, 0 < m ∧
    (∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, B < p ∧ p < q) ∧
    ∀ r ∈ m.primeFactors, Odd r ∧
      r ∣ k ^ (m / r ^ m.factorization r) + (k - 1) ∧
      r ^ m.factorization r ∣ (k - 1) ^ (r - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a327468_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k B hhi
  by_cases h : k ≤ 75
  · exact h1 k B h
  · exact h2 k B (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a327468_R1_H2_R1_H2_R1_H1_R1_H1_R1
