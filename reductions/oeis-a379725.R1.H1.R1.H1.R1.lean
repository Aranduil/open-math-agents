import OMAReductions.R_oeis_a379725_R1_H1_R1

/-!
Bisect H1 at P = 150.
-/

namespace OMA.R_oeis_a379725_R1_H1_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ P : ℕ, P ≤ 150 → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

def H2 : Prop :=
  ∀ P : ℕ, 150 < P → P ≤ 300 → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1_H1_R1.H1 := by
  intro h1 h2 P hhi
  by_cases h : P ≤ 150
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a379725_R1_H1_R1_H1_R1
