import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory AffineMap Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ {n : ℕ}, n ≤ 300 → 4 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

def H2 : Prop :=
  ∀ {n : ℕ}, 300 < n → 4 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 1 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℕ),
        F ⊆ ⋃ j, Metric.ball (x j) ((1 / 2 : ℝ) ^ k j) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ k j) ^ s

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
