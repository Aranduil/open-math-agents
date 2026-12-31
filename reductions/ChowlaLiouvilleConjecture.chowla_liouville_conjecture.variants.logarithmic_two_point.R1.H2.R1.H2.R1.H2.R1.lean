import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1_H2_R1_H2_R1

/-!
Refine H2 at a = 1204.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1_H2_R1_H2_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ a : ℕ, 602 < a → a ≤ 1204 → Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Even n),
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      atTop (𝓝 0)

def H2 : Prop :=
  ∀ a : ℕ, 1204 < a → Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Even n),
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 1204
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1_H2_R1_H2_R1_H2_R1
