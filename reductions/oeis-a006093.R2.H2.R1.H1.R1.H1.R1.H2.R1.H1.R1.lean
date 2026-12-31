import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 at i = 150.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ i j s t : ℕ, i ≤ 150 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

def H2 : Prop :=
  ∀ i j s t : ℕ, 150 < i → i ≤ 300 → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 2 i j ≠ intervalSum 1 2 s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 i j s t hhi
  by_cases h : i ≤ 150
  · exact h1 i j s t h
  · exact h2 i j s t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
