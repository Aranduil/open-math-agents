import OMAReductions.R_oeis_a007497_R1_H3_R2_H1_R1

/-!
Bisect H1 band [257, 557] at n = 407.
-/

namespace OMA.R_oeis_a007497_R1_H3_R2_H1_R1_H1_R1

open OMA.S_oeis_a007497 ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 257 ≤ n → n ≤ 407 → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

def H2 : Prop :=
  ∀ n : ℕ, 407 < n → n ≤ 557 → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 407
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007497_R1_H3_R2_H1_R1_H1_R1
