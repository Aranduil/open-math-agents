import OMAReductions.R_OeisA38107_conjecture_R2_H4_R1

/-!
Bisect H1 at j = 150.
-/

namespace OMA.R_OeisA38107_conjecture_R2_H4_R1_H1_R1

open OeisA38107
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators

def H1 : Prop :=
  ∀ j k u v : ℕ, j ≤ 150 → 2 ≤ j → j ≤ 4 → j ≤ k → 2 ≤ u → u < 262144 → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) ≠ 1 + ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i

open scoped BigOperators

def H2 : Prop :=
  ∀ j k u v : ℕ, 150 < j → j ≤ 300 → 2 ≤ j → j ≤ 4 → j ≤ k → 2 ≤ u → u < 262144 → u ≤ v →
    (∑ i ∈ Finset.Icc j k, (1 : ℝ) / a i) ≠ 1 + ∑ i ∈ Finset.Icc u v, (1 : ℝ)/a i

open scoped BigOperators

theorem main : H1 → H2 → OMA.R_OeisA38107_conjecture_R2_H4_R1.H1 := by
  intro h1 h2 j k u v hhi
  by_cases h : j ≤ 150
  · exact h1 j k u v h
  · exact h2 j k u v (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38107_conjecture_R2_H4_R1_H1_R1
