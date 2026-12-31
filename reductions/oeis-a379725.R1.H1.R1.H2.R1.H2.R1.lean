import OMAReductions.R_oeis_a379725_R1_H1_R1_H2_R1

/-!
Refine H2 at P = 1200.
-/

namespace OMA.R_oeis_a379725_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ P : ℕ, 600 < P → P ≤ 1200 → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

def H2 : Prop :=
  ∀ P : ℕ, 1200 < P → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 P hlo
  by_cases h : P ≤ 1200
  · exact h1 P hlo h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a379725_R1_H1_R1_H2_R1_H2_R1
