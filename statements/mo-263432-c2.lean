-- corrects: mo-263432
import Mathlib

/-!
# The maximin diameter of affine images of plane convex figures is `√3`, for the triangles only

Source: https://mathoverflow.net/questions/263432
Credit: @pankajarm

A compact convex figure `C` in the plane is transformed by an invertible affine map to a figure `C'`
that contains a disc of diameter 1, and the diameter of `C'` is made as small as possible. The source
asks for `sup_C inf_{C'} diam C'` and for the worst figure `C`.

The answer is `√3`, and the worst figures are the triangles. The theorem states three things.

* `sup_C inf_{C'} diam C' = √3`.
* A figure `C` satisfies `inf_{C'} diam C' = √3` if and only if it is a (nondegenerate) triangle. So
  the supremum is attained, by every triangle and by no other figure.
* Every figure `C` has an image `C'` that contains a disc of diameter 1 and has diameter at most `√3`,
  so the bound `√3` is reached by a transformed figure and not only approached.

Conventions. The plane is `EuclideanSpace ℝ (Fin 2)`. A figure is a compact convex set with nonempty
interior. The condition on the interior is implicit in the source: a compact convex set with empty
interior lies on a line, none of its affine images contains a disc, and there is no `C'` for it. The
invertible affine maps are the affine equivalences of the plane with itself, so scaling by different
factors in different directions is included. The diameter `Metric.ediam` is the supremum of the
distances between two points of the set, as an extended nonnegative real. The infimum and the supremum
are taken in the extended nonnegative reals, where they always exist and an infimum over no map would
be `∞`.

The answer of Franka Waaldijk on the source page (March 2017, not accepted) gives the upper bound by
John's theorem on the ellipse of maximal area and remarks of Keith Ball, and says that the triangle is
the worst case. The proof given with this statement also starts from the ellipse of maximal area.

Earlier work. The result is published: René Brandenberg and Florian Grundbacher, *Tightening
Inequalities on Volume Extremal k-Ellipsoids Using Asymmetry Measures*, https://arxiv.org/abs/2501.00653
(31 December 2024), Theorem 5.5, prove in every dimension `n` that the least ratio of the diameter of
`AK` to twice its inradius over invertible linear maps `A` is at most `√(n(n+1)/2)`, with equality if and
only if `K` is a simplex, and the least value is attained; for `n = 2` these are the three statements
here. JB-EE pointed this out in a comment on the upstream review issue 382404 (Qwert-ly, 27 December
2026). Only the Lean proof is ours.

The former edition only stated, in coordinates, that the unit square contains the disc of diameter 1
about its center and has diameter `√2`. It had no affine map, no infimum, no supremum over figures, no
triangle and no value `√3`.
-/

namespace OMA.S_mo_263432_c2

open scoped ENNReal

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A compact convex figure in the plane (with nonempty interior). -/
def IsFigure (C : Set Plane) : Prop :=
  IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty

/-- The set contains a disc of diameter 1. -/
def ContainsUnitDiameterDisc (C : Set Plane) : Prop :=
  ∃ c : Plane, Metric.closedBall c (1 / 2) ⊆ C

/-- The infimum of `diam C'` over the images `C'` of `C` under invertible affine maps such that `C'`
contains a disc of diameter 1. -/
noncomputable def minDiam (C : Set Plane) : ℝ≥0∞ :=
  ⨅ (T : Plane ≃ᵃ[ℝ] Plane) (_ : ContainsUnitDiameterDisc (T '' C)), Metric.ediam (T '' C)

/-- `C` is a nondegenerate triangle: the convex hull of three points that are not on a line. -/
def IsTriangle (C : Set Plane) : Prop :=
  ∃ p : Fin 3 → Plane, AffineIndependent ℝ p ∧ C = convexHull ℝ (Set.range p)

theorem main :
    (⨆ (C : Set Plane) (_ : IsFigure C), minDiam C) = ENNReal.ofReal (√3) ∧
    (∀ C : Set Plane, IsFigure C → (minDiam C = ENNReal.ofReal (√3) ↔ IsTriangle C)) ∧
    (∀ C : Set Plane, IsFigure C → ∃ T : Plane ≃ᵃ[ℝ] Plane,
      ContainsUnitDiameterDisc (T '' C) ∧ Metric.ediam (T '' C) ≤ ENNReal.ofReal (√3)) := by
  sorry

end OMA.S_mo_263432_c2
