import OMAReductions.R_mo_46444_R2_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_46444_R2_H3_R1_H2_R1

open Subgroup
open scoped BigOperators
open Matrix Subgroup

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ¬ OMA.S_mo_46444.HasGnu (p ^ 5) (p ^ 5)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ¬ OMA.S_mo_46444.HasGnu (p ^ 5) (p ^ 5)

theorem main : H1 → H2 → OMA.R_mo_46444_R2_H3_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_46444_R2_H3_R1_H2_R1
