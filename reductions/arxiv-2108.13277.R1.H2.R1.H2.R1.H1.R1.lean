import OMAReductions.R_arxiv_2108_13277_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2108_13277_R1_H2_R1_H2_R1_H1_R1

open scoped Pointwise
open Set Metric

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ 2 ^ n ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
    (¬ ∃ V : Finset (EuclideanSpace ℝ (Fin n)),
      V.card ≤ 2 ^ n ∧ K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) →
    ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ 2 ^ n ∧
      ∀ x ∈ K, ∃ d ∈ D, ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior K

theorem main : H1 → H2 → OMA.R_arxiv_2108_13277_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2108_13277_R1_H2_R1_H2_R1_H1_R1
