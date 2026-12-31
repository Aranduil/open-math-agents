import OMAReductions.R_Erdos940_erdos_940_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at degree = 454.
-/

namespace OMA.R_Erdos940_erdos_940_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter
open scoped BigOperators Topology Classical

def H1 : Prop :=
  ∀ degree : ℕ, 303 < degree → degree ≤ 454 → ∀ multiplicity ≥ 2, {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = multiplicity}.HasDensity 0

def H2 : Prop :=
  ∀ degree : ℕ, 454 < degree → degree ≤ 606 → ∀ multiplicity ≥ 2, {value : ℕ | {roots : Fin degree → ℕ |
    Monotone roots ∧ ∑ index, (roots index) ^ degree = value}.ncard = multiplicity}.HasDensity 0

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 degree hlo hhi
  by_cases h : degree ≤ 454
  · exact h1 degree hlo h
  · exact h2 degree (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos940_erdos_940_R1_H1_R1_H2_R1_H2_R1_H1_R1
