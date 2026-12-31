import OMAReductions.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 23260.
-/

namespace OMA.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a362018

def H1 : Prop :=
  ∀ k : ℕ, 11630 < k → k ≤ 23260 → ¬ IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 23260 < k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 23260
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362018_R1_H2_R1_H2_R1_H2_R1_H2_R1
