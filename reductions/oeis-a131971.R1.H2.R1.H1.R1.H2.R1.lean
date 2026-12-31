import OMAReductions.R_oeis_a131971_R1_H2_R1_H1_R1

/-!
Bisect H2 band (11, 20] at k = 15.
-/

namespace OMA.R_oeis_a131971_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a131971

def H1 : Prop :=
  ∀ k : ℕ, 11 < k → k ≤ 15 → ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k → a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → k ≤ 20 → ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k → a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)

theorem main : H1 → H2 → OMA.R_oeis_a131971_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 15
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a131971_R1_H2_R1_H1_R1_H2_R1
