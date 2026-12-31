import Mathlib

/-!
# A one-fold overlap minimum of algebraic degree six

Source: https://mathoverflow.net/questions/489200

The source asks whether a one-fold extremum can force degree greater than five.
We require the crease to pass through an interior point of a rational square.
Place this point at the origin, so the square is `[-4, 5]²`. Every unoriented
crease through the origin has a representative of slope `t ∈ [-1, 1]` after
possibly interchanging the coordinates, a symmetry of this pinned square.

The folded overlap is half the area of the polygon formed by intersecting the
square with its reflection. Away from slopes `0, ±1`, each side of the square
has a corresponding reflected side. The triangles from the origin to these
two side segments have equal areas, so the overlap equals the sum of the four
triangle areas on the original sides. Each clipped interval below is computed
directly from the other square; its length is zero if the interval is empty.
At slopes `0, ±1` the intersection is axis-aligned and its area is immediate.
-/

namespace OMA.S_mo_489200
open scoped Polynomial

noncomputable section

/-- Length of `[-4,5] ∩ [l₁,u₁] ∩ [l₂,u₂]`. -/
def clippedLength (l₁ l₂ u₁ u₂ : ℝ) : ℝ :=
  max 0 (min 5 (min u₁ u₂) - max (-4) (max l₁ l₂))

/-- Length of the portion of a vertical side `x = c` in the reflected square. -/
def verticalLength (t c : ℝ) : ℝ :=
  let a := 1 - t ^ 2
  let b := 2 * t
  let D := 1 + t ^ 2
  if t < 0 then
    clippedLength ((5*D-a*c)/b) ((b*c-5*D)/a) ((-4*D-a*c)/b) ((b*c+4*D)/a)
  else
    clippedLength ((-4*D-a*c)/b) ((b*c-5*D)/a) ((5*D-a*c)/b) ((b*c+4*D)/a)

/-- Length of the portion of a horizontal side `y = c` in the reflected square. -/
def horizontalLength (t c : ℝ) : ℝ :=
  let a := 1 - t ^ 2
  let b := 2 * t
  let D := 1 + t ^ 2
  if t < 0 then
    clippedLength ((-4*D-b*c)/a) ((5*D+a*c)/b) ((5*D-b*c)/a) ((-4*D+a*c)/b)
  else
    clippedLength ((-4*D-b*c)/a) ((-4*D+a*c)/b) ((5*D-b*c)/a) ((5*D+a*c)/b)

/-- The area covered by both halves after folding along the pinned crease. -/
def overlap (t : ℝ) : ℝ :=
  if t = -1 then 32
  else if t = 0 then 36
  else if t = 1 then 81 / 2
  else (5 * verticalLength t 5 + 4 * verticalLength t (-4) +
        5 * horizontalLength t 5 + 4 * horizontalLength t (-4)) / 2

/-- The global overlap minimum is unique up to coordinate interchange, and its slope has degree six. -/
theorem main :
    ∃ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, overlap t ≤ overlap s) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 1, overlap s ≤ overlap t → s = t) ∧
      (∃ p : ℚ[X], p.natDegree = 6 ∧ Irreducible p ∧ Polynomial.aeval t p = 0) := by
  sorry

end

end OMA.S_mo_489200
