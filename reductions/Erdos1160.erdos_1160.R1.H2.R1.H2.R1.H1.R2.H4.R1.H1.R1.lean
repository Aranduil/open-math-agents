import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R2_H4_R1

/-!
Bisect H1 band [6, 306] at m = 156.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R2_H4_R1_H1_R1

open CategoryTheory
open scoped BigOperators commutatorElement

def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → m ≤ 156 → m < 2 ^ (2 ^ 52) + 8 →
    Erdos1160.g (5 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ (m - 1)) ∧
    Erdos1160.g (7 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ (m - 1))

/- ## Section 1: Base Case `m = 5` (`g 20 ≤ g 16` and `g 28 ≤ g 16`) -/

def H2 : Prop :=
  ∀ m : ℕ, 156 < m → m ≤ 306 → m < 2 ^ (2 ^ 52) + 8 →
    Erdos1160.g (5 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ (m - 1)) ∧
    Erdos1160.g (7 * 2 ^ (m - 3)) ≤ Erdos1160.g (2 ^ (m - 1))

/- ## Section 1: Base Case `m = 5` (`g 20 ≤ g 16` and `g 28 ≤ g 16`) -/

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R2_H4_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 156
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1_H1_R2_H4_R1_H1_R1
