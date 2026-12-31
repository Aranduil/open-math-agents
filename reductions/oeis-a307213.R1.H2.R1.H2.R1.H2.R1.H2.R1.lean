import OMAReductions.R_oeis_a307213_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at j = 64992311224.
-/

namespace OMA.R_oeis_a307213_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a307213 (start)

def H1 : Prop :=
  ∀ j : ℕ, 32496155612 < j → j ≤ 64992311224 → ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3)

def H2 : Prop :=
  ∀ j : ℕ, 64992311224 < j → ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3)

theorem main : H1 → H2 → OMA.R_oeis_a307213_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 64992311224
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307213_R1_H2_R1_H2_R1_H2_R1_H2_R1
