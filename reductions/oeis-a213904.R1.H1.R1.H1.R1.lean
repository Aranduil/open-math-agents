import OMAReductions.R_oeis_a213904_R1_H1_R1

/-!
Bisect H1 band [7, 307] at n = 157.
-/

namespace OMA.R_oeis_a213904_R1_H1_R1_H1_R1

open OMA.S_oeis_a213904
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 157 → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ C : ℕ, ∃ X : ℕ, 3 ≤ X ∧
    (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9) <
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)).card : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 157 < n → n ≤ 307 → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ C : ℕ, ∃ X : ℕ, 3 ≤ X ∧
    (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9) <
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a213904_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 157
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a213904_R1_H1_R1_H1_R1
