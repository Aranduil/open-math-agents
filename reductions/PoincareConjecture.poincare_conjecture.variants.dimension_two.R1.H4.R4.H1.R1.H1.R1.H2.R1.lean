import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
import Mathlib

/-!
# Absorbing one chart core by piecewise linear approximation

Credit: @gearashi

`H1` is the piecewise linear Schoenflies extension for a triangle: a continuous injection of the
boundary with finitely many affine pieces extends to such an injection of the triangle, and the
frontier of the image is the image of the boundary. `H2` derives from it Moise's approximation
theorem in the form needed here: a closed embedding of an open part of a finite 2-complex into an
open part of the plane is approximated, as closely as prescribed near each point, by a closed
embedding which is piecewise affine on compact sets; an edge which is carried to the boundary line
of the half-plane stays there, and nothing else touches that line. `H3` absorbs one compact chart
core by means of this approximation.
-/
open Topology Set
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
  AffineIndependent ℝ c →
  let E := EuclideanSpace ℝ (Fin 2)
  let C := convexHull ℝ (range c)
  let P (g : E → E) (A : Set E) := ContinuousOn g A ∧ InjOn g A ∧
    ∃ J : Finset (E →ᵃ[ℝ] E), ∀ x ∈ A, ∃ a ∈ J, g x = a x
  P f (frontier C) → ∃ g, P g C ∧ EqOn g f (frontier C) ∧ frontier (g '' C) = f '' frontier C

def H2 : Prop :=
  (∀ (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
    AffineIndependent ℝ c →
    let E := EuclideanSpace ℝ (Fin 2)
    let C := convexHull ℝ (range c)
    let P (g : E → E) (A : Set E) := ContinuousOn g A ∧ InjOn g A ∧
      ∃ J : Finset (E →ᵃ[ℝ] E), ∀ x ∈ A, ∃ a ∈ J, g x = a x
    P f (frontier C) → ∃ g, P g C ∧ EqOn g f (frontier C) ∧ frontier (g '' C) = f '' frontier C) →
  ∀ (V : Type) [Fintype V] (F : Finset (Finset V)) (O : Set (V → ℝ)) (W : Set (EuclideanSpace ℝ (Fin 2))),
  (∀ t ∈ F, t.card = 3) → IsOpen O → IsOpen W →
  let X := {x | x ∈ O ∧ x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
  ∀ (f : X → W) (μ : X → ℝ), IsClosedEmbedding f →
  (∀ A, IsCompact A → ∃ ε > 0, ∀ x ∈ A, ε ≤ μ x) →
  ∃ q : X → W, IsClosedEmbedding q ∧ (∀ x, dist (q x) (f x) ≤ μ x) ∧
    (∀ A, IsCompact A → ∃ J : Finset ((V → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ∀ x ∈ A, ∃ a ∈ J, (q x).1 = a x.1) ∧
    ((∀ t ∈ F, ∃ b ⊆ t, b.card ≤ 2 ∧
        ∀ x : X, (∀ v ∉ t, x.1 v = 0) → ((f x).1 0 = 0 ↔ ∀ v ∉ b, x.1 v = 0)) →
      (∀ x, 0 ≤ (f x).1 0) → ∀ x, 0 ≤ (q x).1 0 ∧ ((q x).1 0 = 0 ↔ (f x).1 0 = 0))

def H3 : Prop :=
  (∀ (V : Type) [Fintype V] (F : Finset (Finset V)) (O : Set (V → ℝ)) (W : Set (EuclideanSpace ℝ (Fin 2))),
    (∀ t ∈ F, t.card = 3) → IsOpen O → IsOpen W →
    let X := {x | x ∈ O ∧ x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0}
    ∀ (f : X → W) (μ : X → ℝ), IsClosedEmbedding f →
    (∀ A, IsCompact A → ∃ ε > 0, ∀ x ∈ A, ε ≤ μ x) →
    ∃ q : X → W, IsClosedEmbedding q ∧ (∀ x, dist (q x) (f x) ≤ μ x) ∧
      (∀ A, IsCompact A → ∃ J : Finset ((V → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)),
        ∀ x ∈ A, ∃ a ∈ J, (q x).1 = a x.1) ∧
      ((∀ t ∈ F, ∃ b ⊆ t, b.card ≤ 2 ∧
          ∀ x : X, (∀ v ∉ t, x.1 v = 0) → ((f x).1 0 = 0 ↔ ∀ v ∉ b, x.1 v = 0)) →
        (∀ x, 0 ≤ (f x).1 0) → ∀ x, 0 ≤ (q x).1 0 ∧ ((q x).1 0 = 0 ↔ (f x).1 0 = 0))) →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M],
  let E := EuclideanSpace ℝ (Fin 2)
  let D (b : Bool) := if b then {p ∈ Metric.ball (0 : E) 1 | 0 ≤ p 0} else Metric.ball (0 : E) 1
  let B := (modelWithCornersEuclideanHalfSpace 2).boundary M
  let Core (K : Set M) := ∃ (b : Bool) (U : Set M) (_ : IsOpen U) (h : U ≃ₜ D b),
    (∀ y : U, y.1 ∈ B ↔ b = true ∧ (h y).1 0 = 0) ∧
    K = Subtype.val '' {y : U | (h y).1 ∈ Metric.closedBall 0 (1 / 2)}
  let Absorbed (A : Set M) := IsCompact A ∧
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V))
      (e : {x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} → M),
      (∀ t ∈ F, t.card = 3) ∧ IsEmbedding e ∧ A ⊆ interior (range e) ∧
      (∀ d ∈ F.biUnion (·.powersetCard 2), (F.filter (d ⊆ ·)).card ≤ 2) ∧
      ∀ t ∈ F, ∃ b ⊆ t, b.card ≤ 2 ∧
        ∀ x, (∀ v ∉ t, x.1 v = 0) → (e x ∈ B ↔ ∀ v ∉ b, x.1 v = 0)
  ∀ A K, Absorbed A → Core K → Absorbed (A ∪ K)

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1.H2 :=
  fun h1 h2 h3 M _ _ _ _ _ _ ↦ h3 (h2 h1) M

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1_H2_R1
