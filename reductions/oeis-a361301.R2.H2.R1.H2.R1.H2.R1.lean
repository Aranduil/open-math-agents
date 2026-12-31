import OMAReductions.R_oeis_a361301_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_oeis_a361301_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a361301

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    2 * n + 1 = 2 ^ a * r + p

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    2 * n + 1 = 2 ^ a * r + p

theorem main : H1 → H2 → OMA.R_oeis_a361301_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a361301_R2_H2_R1_H2_R1_H2_R1
