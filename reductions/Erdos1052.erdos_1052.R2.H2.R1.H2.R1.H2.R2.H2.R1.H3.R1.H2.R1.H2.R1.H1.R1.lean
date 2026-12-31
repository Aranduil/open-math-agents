import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → p % 3 = 2 → p ≤ 3

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → p % 3 = 2 → p ≤ 3

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
