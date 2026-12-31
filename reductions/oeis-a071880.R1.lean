import OMAStatements.S_oeis_a071880

-- Reduction oeis-a071880.R1 of A071880: Number of combinatorial types of n-dimensional parallelohedra.
-- Credit: @adavidzh

namespace OMA.R_oeis_a071880_R1
open OMA.S_oeis_a071880
open scoped Pointwise

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) (T : Set (EuclideanSpace ℝ (Fin n))), n % 2 = 0 → (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).Nonempty →
      (⋃ t ∈ T, (t +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) = Set.univ →
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (interior (t +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
          (interior (t' +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))) →
      ∃ (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
        (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
        A '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) = voronoiCell b

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) (T : Set (EuclideanSpace ℝ (Fin n))), n % 2 ≠ 0 → (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))).Nonempty →
      (⋃ t ∈ T, (t +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))))) = Set.univ →
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (interior (t +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))
          (interior (t' +ᵥ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))))) →
      ∃ (A : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
        (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
        A '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) = voronoiCell b

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a071880.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n S T
  by_cases hc : n % 2 = 0
  · exact @h1 n S T hc
  · exact @h2 n S T hc

end OMA.R_oeis_a071880_R1
