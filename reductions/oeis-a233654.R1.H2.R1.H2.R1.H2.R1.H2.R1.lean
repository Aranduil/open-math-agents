import OMAReductions.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2448.
-/

namespace OMA.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1224 < n → n ≤ 2448 → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

def H2 : Prop :=
  ∀ n : ℕ, 2448 < n → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

theorem main : H1 → H2 → OMA.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2448
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233654_R1_H2_R1_H2_R1_H2_R1_H2_R1
