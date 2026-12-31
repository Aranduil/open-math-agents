import OMAReductions.R_oeis_a301601_R1_H3_R1

/-!
Refine H1 at p = 164.
-/

namespace OMA.R_oeis_a301601_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 82 < p → p ≤ 164 → p.Prime → OMA.S_oeis_a301601.IsTerm p

def H2 : Prop :=
  ∀ p : ℕ, 164 < p → p.Prime → OMA.S_oeis_a301601.IsTerm p

theorem main : H1 → H2 → OMA.R_oeis_a301601_R1_H3_R1.H1 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 164
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a301601_R1_H3_R1_H1_R1
