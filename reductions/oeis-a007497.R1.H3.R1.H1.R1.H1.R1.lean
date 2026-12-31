import OMAReductions.R_oeis_a007497_R1_H3_R1_H1_R1

/-!
Bisect H1 band [55, 355] at n = 205.
-/

namespace OMA.R_oeis_a007497_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n : ℕ, 55 ≤ n → n ≤ 205 → ∃ p ∈ (a n).primeFactors, 3 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p)

def H2 : Prop :=
  ∀ n : ℕ, 205 < n → n ≤ 355 → ∃ p ∈ (a n).primeFactors, 3 ∣ ArithmeticFunction.sigma 1 (p ^ (a n).factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 205
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007497_R1_H3_R1_H1_R1_H1_R1
