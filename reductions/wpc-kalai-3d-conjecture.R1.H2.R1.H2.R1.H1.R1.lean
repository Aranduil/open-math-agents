import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1

/-!
Bisect H1 at d = 150.
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_kalai_3d_conjecture

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 150 → 6 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ S.card →
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → 6 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      d + 1 ≤ S.card →
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 150
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_kalai_3d_conjecture_R1_H2_R1_H2_R1_H1_R1
