import OMAReductions.R_oeis_a179406_R1_H2_R1_H2_R1

/-!
Refine H2 at x = 806893408.
-/

namespace OMA.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a179406

def H1 : Prop :=
  ∀ x : ℕ, 403446704 < x → x ≤ 806893408 → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

def H2 : Prop :=
  ∀ x : ℕ, 806893408 < x → ¬ IsSquare x →
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a179406_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 806893408
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a179406_R1_H2_R1_H2_R1_H2_R1
