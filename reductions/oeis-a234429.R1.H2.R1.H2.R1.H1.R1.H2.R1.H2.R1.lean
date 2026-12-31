import OMAReductions.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1648.
-/

namespace OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a234429

def H1 : Prop :=
  ∀ m : ℕ, 824 < m → m ≤ 1648 → m % 9 = 4 →
    ∃ s : ℕ, m ≤ s ∧ s ≤ m + 9 ∧ s % 9 = 4 ∧ IsTerm s

def H2 : Prop :=
  ∀ m : ℕ, 1648 < m → m % 9 = 4 →
    ∃ s : ℕ, m ≤ s ∧ s ≤ m + 9 ∧ s % 9 = 4 ∧ IsTerm s

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1648
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
