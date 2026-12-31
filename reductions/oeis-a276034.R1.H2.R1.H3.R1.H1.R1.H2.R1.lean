import OMAReductions.R_oeis_a276034_R1_H2_R1_H3_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_oeis_a276034_R1_H2_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a276034

def H1 : Prop :=
  ∀ k n : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 10 ≤ k → 5 * 3 ^ (k - 1) ≤ 2 * n → n < 3 ^ k →
    ∃ p : ℕ, (3 ^ k + 1) / 2 ≤ p ∧ p ≤ n ∧
      p.Prime ∧ (2 * n - p).Prime ∧ (2 * 3 ^ k - p).Prime ∧ (2 * 3 ^ k - (2 * n - p)).Prime

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → k ≤ 300 → 10 ≤ k → 5 * 3 ^ (k - 1) ≤ 2 * n → n < 3 ^ k →
    ∃ p : ℕ, (3 ^ k + 1) / 2 ≤ p ∧ p ≤ n ∧
      p.Prime ∧ (2 * n - p).Prime ∧ (2 * 3 ^ k - p).Prime ∧ (2 * 3 ^ k - (2 * n - p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a276034_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k n hlo
  by_cases h : k ≤ 300
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a276034_R1_H2_R1_H3_R1_H1_R1_H2_R1
