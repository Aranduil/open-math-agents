import OMAReductions.R_oeis_a250209_R2_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_oeis_a250209_R2_H1_R1_H1_R1_H1_R1

open Polynomial Finset ArithmeticFunction OMA.S_oeis_a250209
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 75 → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

def H2 : Prop :=
  ∀ q r : ℕ, 75 < q → q ≤ 150 → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

theorem main : H1 → H2 → OMA.R_oeis_a250209_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 q r hhi
  by_cases h : q ≤ 75
  · exact h1 q r h
  · exact h2 q r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a250209_R2_H1_R1_H1_R1_H1_R1
