import OMAReductions.R_oeis_a388020_R2_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a388020_R2_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a388020
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ q s : ℕ, q ≤ 75 → q.Prime → q % 4 = 1 → Odd s → q.Coprime s →
    (q+1) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q*s^2

def H2 : Prop :=
  ∀ q s : ℕ, 75 < q → q ≤ 150 → q.Prime → q % 4 = 1 → Odd s → q.Coprime s →
    (q+1) * OMA.S_oeis_a388020.sigma (s^2) ≠ 2*q*s^2

theorem main : H1 → H2 → OMA.R_oeis_a388020_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 q s hhi
  by_cases h : q ≤ 75
  · exact h1 q s h
  · exact h2 q s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a388020_R2_H1_R1_H1_R1_H1_R1
