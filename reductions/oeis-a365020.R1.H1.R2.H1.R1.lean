import OMAReductions.R_oeis_a365020_R1_H1_R2

/-!
Refine H1 at p = 200000.
-/

namespace OMA.R_oeis_a365020_R1_H1_R2_H1_R1

open OMA.S_oeis_a365020

def H1 : Prop :=
  ∀ p : ℕ, 100000 < p → p ≤ 200000 → p.Prime → ¬ IsSquare (-5385 : ZMod p) → IsTerm p

def H2 : Prop :=
  ∀ p : ℕ, 200000 < p → p.Prime → ¬ IsSquare (-5385 : ZMod p) → IsTerm p

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1_H1_R2.H1 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 200000
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365020_R1_H1_R2_H1_R1
