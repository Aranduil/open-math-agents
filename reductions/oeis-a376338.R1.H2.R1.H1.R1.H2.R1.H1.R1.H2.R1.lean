import OMAReductions.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Nat OMA.S_oeis_a376338

def H1 : Prop :=
  ∀ p e : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → p % 4 = 3 → 3 ≤ e → ¬ IsTerm (p ^ e)

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 300 → p.Prime → p % 4 = 3 → 3 ≤ e → ¬ IsTerm (p ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p e hlo
  by_cases h : p ≤ 300
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
