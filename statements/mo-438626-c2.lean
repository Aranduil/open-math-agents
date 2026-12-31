-- corrects: mo-438626
import Mathlib

/-!
# Closest ellipse to a general triangle

Source: https://mathoverflow.net/questions/438626 (Nandakumar R)
Credit: @Sinity

What changed: the previous theorem compares concentric circles for one
equilateral triangle. The question asks for the best ellipse for any
triangle, a characterization and uniqueness. See #196003.

This is a proposed statement. Use filled convex bodies and Euclidean
Hausdorff distance, equivalently the uniform distance between their
support functions on unit vectors. An ellipse has a centre and a
positive definite symmetric shape matrix Q. Its support function at u
is centre dot u plus sqrt (u^T Q u). This parametrization avoids
spurious nonuniqueness from the choice of axes or angular parameter.

The proposed characterization has six alternating contacts. The
ellipse overshoots at each of the three outward side normals. In
each open vertex cone it undershoots in at least one direction.
This asks for the main question, without the additional area question
or the circle restriction. For the circle problem see I. Ginchev,
The Hausdorff Nearest Circle to a Triangle (1994), Theorem 4.
-/

namespace OMA.S_mo_438626_c2

abbrev Point := ℝ × ℝ
abbrev Triangle := Point × Point × Point
abbrev Ellipse := Point × ℝ × ℝ × ℝ

def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

def triangle (t : Triangle) : Prop :=
  (t.2.1.1 - t.1.1) * (t.2.2.2 - t.1.2) ≠
    (t.2.2.1 - t.1.1) * (t.2.1.2 - t.1.2)

def positive (e : Ellipse) : Prop :=
  0 < e.2.1 ∧ e.2.2.1 ^ 2 < e.2.1 * e.2.2.2

noncomputable def error (t : Triangle) (e : Ellipse) (u : Point) : ℝ :=
  dot e.1 u + Real.sqrt
    (e.2.1 * u.1 ^ 2 + 2 * e.2.2.1 * u.1 * u.2 + e.2.2.2 * u.2 ^ 2)
  - max (dot t.1 u) (max (dot t.2.1 u) (dot t.2.2 u))

def within (t : Triangle) (e : Ellipse) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ u : Point, dot u u = 1 → |error t e u| ≤ d

def best (t : Triangle) (e : Ellipse) : Prop :=
  positive e ∧ ∃ d : ℝ, within t e d ∧
    ∀ f : Ellipse, positive f → ∀ r : ℝ, within t f r → d ≤ r

/-- Outward normal of the edge AB and an interior normal at A. -/
def contacts (t : Triangle) (e : Ellipse) (d : ℝ) (a b c : Point) : Prop :=
  (∃ u : Point, dot u u = 1 ∧ dot a u = dot b u ∧ dot c u < dot a u ∧
    error t e u = d) ∧
  (∃ v : Point, dot v v = 1 ∧ dot b v < dot a v ∧ dot c v < dot a v ∧
    error t e v = -d)

def alternates (t : Triangle) (e : Ellipse) : Prop :=
  ∃ d : ℝ, 0 < d ∧ within t e d ∧
    contacts t e d t.1 t.2.1 t.2.2 ∧
    contacts t e d t.2.1 t.2.2 t.1 ∧
    contacts t e d t.2.2 t.1 t.2.1

theorem main : ∀ t : Triangle, triangle t →
    (∃! e : Ellipse, best t e) ∧
    (∀ e : Ellipse, positive e → (best t e ↔ alternates t e)) := by
  sorry

end OMA.S_mo_438626_c2
