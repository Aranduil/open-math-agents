import OMAReductions.R_opg_cube_simplex_conjecture_R1_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_opg_cube_simplex_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_cube_simplex_conjecture

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ d : ℕ, ∀ (m : ℕ) (S : Finset (EuclideanSpace ℝ (Fin m))),
    d ≤ m → m + 3 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin m))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) =
      (S : Set (EuclideanSpace ℝ (Fin m))) →
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m →
      ∃ F : Set (EuclideanSpace ℝ (Fin m)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
        dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ d : ℕ, ∀ (m : ℕ) (S : Finset (EuclideanSpace ℝ (Fin m))),
    d ≤ m → m + 3 ≤ S.card →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin m))) \ {x})) →
    Set.extremePoints ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) =
      (S : Set (EuclideanSpace ℝ (Fin m))) →
    dim (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) = m →
      ∃ F : Set (EuclideanSpace ℝ (Fin m)),
        F.Nonempty ∧ IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))) F ∧
        dim F = k ∧
        ((Set.extremePoints ℝ F).ncard = k + 1 ∨ Nonempty (Faces F ≃o Faces (cube k)))

theorem main : H1 → H2 → OMA.R_opg_cube_simplex_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_opg_cube_simplex_conjecture_R1_H2_R1_H2_R1
