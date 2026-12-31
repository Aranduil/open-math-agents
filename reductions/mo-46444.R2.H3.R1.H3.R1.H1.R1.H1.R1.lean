import OMAReductions.R_mo_46444_R2_H3_R1_H3_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_mo_46444_R2_H3_R1_H3_R1_H1_R1_H1_R1

open Subgroup
open scoped BigOperators
open Matrix Subgroup

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 75 → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

def H2 : Prop :=
  ∀ p k : ℕ, 75 < p → p ≤ 150 → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

theorem main : H1 → H2 → OMA.R_mo_46444_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p k hhi
  by_cases h : p ≤ 75
  · exact h1 p k h
  · exact h2 p k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_46444_R2_H3_R1_H3_R1_H1_R1_H1_R1
