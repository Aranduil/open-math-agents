import OMAReductions.R_oeis_a007497_R1_H3_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 2228.
-/

namespace OMA.R_oeis_a007497_R1_H3_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497 ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 1114 < n → n ≤ 2228 → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

def H2 : Prop :=
  ∀ n : ℕ, 2228 < n → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007497_R1_H3_R2_H1_R1_H2_R1_H2_R1
