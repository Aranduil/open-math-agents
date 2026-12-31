import OMAReductions.R_oeis_a237016_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 2436.
-/

namespace OMA.R_oeis_a237016_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open OMA.S_oeis_a237016

def H1 : Prop :=
  ∀ n : ℕ, 1218 < n → n ≤ 2436 → ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (sigma 1 k * sigma 1 (n - k))

def H2 : Prop :=
  ∀ n : ℕ, 2436 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (sigma 1 k * sigma 1 (n - k))

theorem main : H1 → H2 → OMA.R_oeis_a237016_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2436
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237016_R1_H3_R1_H2_R1_H2_R1
