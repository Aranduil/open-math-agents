import OMAReductions.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Nat OMA.S_oeis_a376338

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 75 → p.Prime → p % 4 = 3 → 3 ≤ e → ¬ IsTerm (p ^ e)

def H2 : Prop :=
  ∀ p e : ℕ, 75 < p → p ≤ 150 → p.Prime → p % 4 = 3 → 3 ≤ e → ¬ IsTerm (p ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p e hhi
  by_cases h : p ≤ 75
  · exact h1 p e h
  · exact h2 p e (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
