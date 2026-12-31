import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at s = 450.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Erdos1160 CategoryTheory Finset

def H1 : Prop :=
  ∀ s : ℕ, 300 < s → s ≤ 450 → Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

def H2 : Prop :=
  ∀ s : ℕ, 450 < s → s ≤ 600 → Nat.card ({z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}) ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 s hlo hhi
  by_cases h : s ≤ 450
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1
