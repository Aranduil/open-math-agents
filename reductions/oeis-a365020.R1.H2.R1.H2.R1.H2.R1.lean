import OMAReductions.R_oeis_a365020_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 756.
-/

namespace OMA.R_oeis_a365020_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a365020

def H1 : Prop :=
  ∀ k : ℕ, 378 < k → k ≤ 756 → IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 756 < k → IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 756
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365020_R1_H2_R1_H2_R1_H2_R1
