import OMAReductions.R_oeis_a239546_R2_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a239546_R2_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset OMA.S_oeis_a239546
open scoped sigma

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → m.Perfect → Odd m → 10 ≤ m.primeFactors.card

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → m.Perfect → Odd m → 10 ≤ m.primeFactors.card

theorem main : H1 → H2 → OMA.R_oeis_a239546_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239546_R2_H1_R1_H2_R1_H2_R1
