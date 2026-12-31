import OMAReductions.R_oeis_a250209_R2_H1_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_oeis_a250209_R2_H1_R1_H1_R1_H2_R1

open Polynomial Finset ArithmeticFunction OMA.S_oeis_a250209
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ q r : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q ≤ 300 → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

theorem main : H1 → H2 → OMA.R_oeis_a250209_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 300
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a250209_R2_H1_R1_H1_R1_H2_R1
