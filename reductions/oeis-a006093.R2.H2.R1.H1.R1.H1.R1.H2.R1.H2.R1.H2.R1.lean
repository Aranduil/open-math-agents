import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at i = 1200.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ i j s t : ℕ, 600 < i → i ≤ 1200 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

def H2 : Prop :=
  ∀ i j s t : ℕ, 1200 < i → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i j s t hlo
  by_cases h : i ≤ 1200
  · exact h1 i j s t hlo h
  · exact h2 i j s t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
