import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1796.
-/

namespace OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a091508

def H1 : Prop :=
  ∀ m : ℕ, 898 < m → m ≤ 1796 → (m % 6 = 3 ∨ m % 6 = 5) → ∃ j, b m j = 1

def H2 : Prop :=
  ∀ m : ℕ, 1796 < m → (m % 6 = 3 ∨ m % 6 = 5) → ∃ j, b m j = 1

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1796
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
