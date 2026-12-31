import OMAReductions.R_oeis_a291712_R1_H1_R1_H2_R1

/-!
Refine H2 at i = 1204.
-/

namespace OMA.R_oeis_a291712_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a291712

def H1 : Prop :=
  ∀ i : ℕ, 602 < i → i ≤ 1204 → a i < a (i + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

def H2 : Prop :=
  ∀ i : ℕ, 1204 < i → a i < a (i + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases h : i ≤ 1204
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a291712_R1_H1_R1_H2_R1_H2_R1
