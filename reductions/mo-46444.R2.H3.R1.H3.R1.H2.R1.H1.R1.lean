import OMAReductions.R_mo_46444_R2_H3_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_mo_46444_R2_H3_R1_H3_R1_H2_R1_H1_R1

open Subgroup
open scoped BigOperators
open Matrix Subgroup

def H1 : Prop :=
  ∀ p k : ℕ, 300 < p → p ≤ 450 → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

def H2 : Prop :=
  ∀ p k : ℕ, 450 < p → p ≤ 600 → p.Prime → (k = 6 ∨ (k = 7 ∧ 3 ≤ p)) → ¬ OMA.S_mo_46444.HasGnu (p ^ k) (p ^ k)

theorem main : H1 → H2 → OMA.R_mo_46444_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p k hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_46444_R2_H3_R1_H3_R1_H2_R1_H1_R1
