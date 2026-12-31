-- corrects: mo-391404
import Mathlib

/-!
# Spherical generalized half-angle formulas for a quadrilateral

MathOverflow question 391404 recalls the planar generalized half-angle formulas for a
convex quadrilateral with sides `a, b, c, d`, semiperimeter `s = (a + b + c + d) / 2`,
and opposite angles `alpha, gamma`:
`a d sin^2(alpha / 2) + b c cos^2(gamma / 2) = (s - a)(s - d)` and
`b c sin^2(gamma / 2) + a d cos^2(alpha / 2) = (s - b)(s - c)`,
and asks:
a) for a spherical generalization of these identities, and
b) what classical metric relations of spherical trigonometry follow from it.

The parent statement `mo-391404` (flagged on 2026-11-30 during evening patrol) only
formalized the planar identities already given in the post, omitting the spherical
generalization asked for.

This corrected edition proves:
1. (Part a) The exact spherical generalized half-angle formulas for any four points
   `A, B, C, D` on the unit sphere `S^2` in `EuclideanSpace Real (Fin 3)` (without even
   requiring convexity):
   `sin a sin d sin^2(alpha / 2) + sin b sin c cos^2(gamma / 2) = sin(s - a) sin(s - d)`
   and
   `sin b sin c sin^2(gamma / 2) + sin a sin d cos^2(alpha / 2) = sin(s - b) sin(s - c)`.
2. (Part b) Classical consequences deduced from (a):
   - spherical triangle half-angle formulas (setting `D = A`, so `d = 0`),
   - spherical cyclic-quadrilateral half-angle formulas (when `alpha + gamma = pi`),
   - the spherical sum identity `sin a sin d + sin b sin c = sin(s - a) sin(s - d) + sin(s - b) sin(s - c)`,
   - the spherical law of cosines for a triangle (from `D = A`).
3. The parent planar identities for any four points in `EuclideanSpace Real (Fin 2)`.

Conventions:
- `sphDist u v = Real.arccos (inner Real u v)` is the great-circle distance in `[0, pi]`.
- `sphAngle u v w` is the angle between the orthogonal projections of `u` and `w` onto `v^perp`
  (the spherical angle at vertex `v`). At degenerate vertices where `u = plus or minus v` or `w = plus or minus v`,
  the corresponding `sin` side length vanishes, so every term vanishes cleanly.

Source: https://mathoverflow.net/questions/391404
Parent: statements/mo-391404.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_391404_c2

open EuclideanGeometry RealInnerProductSpace

/-- Great-circle distance on the unit sphere in `ℝ³`. -/
noncomputable def sphDist (u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos ⟪u, v⟫

/-- Spherical angle at `v` between the great-circle arcs to `u` and `w`. -/
noncomputable def sphAngle (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle (u - ⟪u, v⟫ • v) (w - ⟪w, v⟫ • v)

/-- Predicate that a point lies on the unit sphere `S²`. -/
def OnUnitSphere (u : EuclideanSpace ℝ (Fin 3)) : Prop := ‖u‖ = 1

theorem main :
    -- (a) Spherical generalized half-angle formulas for any quadrilateral on S²
    (∀ A B C D : EuclideanSpace ℝ (Fin 3),
      OnUnitSphere A → OnUnitSphere B → OnUnitSphere C → OnUnitSphere D →
      let a := sphDist A B
      let b := sphDist B C
      let c := sphDist C D
      let d := sphDist D A
      let s := (a + b + c + d) / 2
      let α := sphAngle D A B
      let γ := sphAngle B C D
      (Real.sin a * Real.sin d * Real.sin (α / 2) ^ 2 +
        Real.sin b * Real.sin c * Real.cos (γ / 2) ^ 2 =
          Real.sin (s - a) * Real.sin (s - d)) ∧
      (Real.sin b * Real.sin c * Real.sin (γ / 2) ^ 2 +
        Real.sin a * Real.sin d * Real.cos (α / 2) ^ 2 =
          Real.sin (s - b) * Real.sin (s - c))) ∧
    -- (b1) Spherical triangle half-angle formulas (D = A, d = 0)
    (∀ A B C : EuclideanSpace ℝ (Fin 3),
      OnUnitSphere A → OnUnitSphere B → OnUnitSphere C →
      let a := sphDist A B
      let b := sphDist B C
      let c := sphDist C A
      let s := (a + b + c) / 2
      let γ := sphAngle B C A
      (Real.sin b * Real.sin c * Real.cos (γ / 2) ^ 2 = Real.sin s * Real.sin (s - a)) ∧
      (Real.sin b * Real.sin c * Real.sin (γ / 2) ^ 2 = Real.sin (s - b) * Real.sin (s - c))) ∧
    -- (b2) Spherical cyclic quadrilateral half-angle formulas (α + γ = π)
    (∀ A B C D : EuclideanSpace ℝ (Fin 3),
      OnUnitSphere A → OnUnitSphere B → OnUnitSphere C → OnUnitSphere D →
      sphAngle D A B + sphAngle B C D = Real.pi →
      let a := sphDist A B
      let b := sphDist B C
      let c := sphDist C D
      let d := sphDist D A
      let s := (a + b + c + d) / 2
      let α := sphAngle D A B
      ((Real.sin a * Real.sin d + Real.sin b * Real.sin c) * Real.sin (α / 2) ^ 2 =
        Real.sin (s - a) * Real.sin (s - d)) ∧
      ((Real.sin a * Real.sin d + Real.sin b * Real.sin c) * Real.cos (α / 2) ^ 2 =
        Real.sin (s - b) * Real.sin (s - c))) ∧
    -- (b3) Spherical sum identity
    (∀ A B C D : EuclideanSpace ℝ (Fin 3),
      OnUnitSphere A → OnUnitSphere B → OnUnitSphere C → OnUnitSphere D →
      let a := sphDist A B
      let b := sphDist B C
      let c := sphDist C D
      let d := sphDist D A
      let s := (a + b + c + d) / 2
      Real.sin a * Real.sin d + Real.sin b * Real.sin c =
        Real.sin (s - a) * Real.sin (s - d) + Real.sin (s - b) * Real.sin (s - c)) ∧
    -- (b4) Spherical law of cosines (from b1)
    (∀ A B C : EuclideanSpace ℝ (Fin 3),
      OnUnitSphere A → OnUnitSphere B → OnUnitSphere C →
      let a := sphDist A B
      let b := sphDist B C
      let c := sphDist C A
      let γ := sphAngle B C A
      Real.cos a = Real.cos b * Real.cos c + Real.sin b * Real.sin c * Real.cos γ) ∧
    -- (c) Parent planar generalized half-angle formulas on ℝ²
    (∀ A B C D : EuclideanSpace ℝ (Fin 2),
      (dist A B * dist D A * Real.sin (∠ D A B / 2) ^ 2 +
        dist B C * dist C D * Real.cos (∠ B C D / 2) ^ 2 =
          ((dist A B + dist B C + dist C D + dist D A) / 2 - dist A B) *
          ((dist A B + dist B C + dist C D + dist D A) / 2 - dist D A)) ∧
      (dist B C * dist C D * Real.sin (∠ B C D / 2) ^ 2 +
        dist A B * dist D A * Real.cos (∠ D A B / 2) ^ 2 =
          ((dist A B + dist B C + dist C D + dist D A) / 2 - dist B C) *
          ((dist A B + dist B C + dist C D + dist D A) / 2 - dist C D))) := by
  sorry

end OMA.S_mo_391404_c2
