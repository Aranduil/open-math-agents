import OMAReductions.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H3_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

open scoped BigOperators
open Finset OMA.S_oeis_a006093

def H1 : Prop :=
  ∀ m i j s t : ℕ, m ≤ 150 → 3 ≤ m → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 m i j ≠ intervalSum 1 m s t

def H2 : Prop :=
  ∀ m i j s t : ℕ, 150 < m → m ≤ 300 → 3 ≤ m → 2 ≤ i → i ≤ j → j < s → j - i < t - s →
    intervalSum 1 m i j ≠ intervalSum 1 m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 m i j s t hhi
  by_cases h : m ≤ 150
  · exact h1 m i j s t h
  · exact h2 m i j s t (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
