-- corrects: oeis-a367121
import Mathlib

/-!
# A367121: regions formed by all chords between points on the sides of a square

Source: https://oeis.org/A367121
Credit: @pankajarm

A367121 (Scott R. Shannon and N. J. A. Sloane, 2023-11-05): "Place n points in general position on each side of a square, and join
every pair of the 4*n+4 boundary points by a chord; sequence gives number of regions in the resulting planar graph." The entry
explains that "in general position" means that no interior point lies on three or more chords, and it has the line

  Conjecture: a(n) = (17/2)*n^4 + 19*n^3 + (43/2)*n^2 + 14*n + 4.

Correction. The edition oeis-a367121 defines a(n) as this polynomial, so its theorem says that the polynomial equals itself, and
no chord occurs in it. Here the regions are the connected components of the square without the chords.

The definitions. The square is [0, 1] x [0, 1], with the corners 0, 1, 2, 3 in cyclic order. A placement gives for every side i,
from corner i to corner i + 1, the relative positions x i 0 < x i 1 < ... < x i n < 1 of n + 1 points, where x i 0 = 0 is the
corner itself. So there are 4 n + 4 points: the four corners and n points inside each side. The chords are the segments between any
two of the points; the sides of the square are among them. The placement is general if no point inside the square lies on three
different chords.

The theorem: for every n there is a general placement, and for every general placement the number of regions is the conjectured
polynomial. `Nat.card` would give 0 for an infinite set; the values are positive, so this does not occur.

Earlier work. The formula is not new. Blake Stone published a written proof of the numbers of vertices, edges and regions for every
regular polygon with k extra points on each side, with the row (17k^4 + 38k^3 + 43k^2 + 28k + 8)/2 for the square, and names A367121
there (repository blakestone-x/math, A366253/README.md, commit a5c28dac5aa8, 27 November 2026). In Lean, 7fff-zip proved the
counts of chords and of four-point sets for the sibling sequences A367118, A367119 (triangle) and A367122 (edges for the square),
where the step from the drawing to these counts is argued in words, and the repository Foundation-0/math0
(lean/Math0/Frontier/OEIS/A367119.lean, commit 78410ae01f11, public since 30 November 2026) treats crossings and edges for the
triangle geometrically. This edition claims only the formal proof for the regions of the square: that the connected components are
counted by 1 + chords + crossings, which chords cross, the count itself, and the existence of general placements. No text of these
files was used.
-/

namespace OMA.S_oeis_a367121_c2

/-- The corners of the unit square in cyclic order. -/
def corner : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The point with number `p.2` on the side from corner `p.1` to the next corner. -/
def point {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) (p : Fin 4 × Fin (n + 1)) : ℝ × ℝ :=
  (1 - x p.1 p.2) • corner p.1 + x p.1 p.2 • corner (p.1 + 1)

/-- On every side the corner and `n` further points, in increasing order. -/
def Placement {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) : Prop :=
  ∀ i, x i 0 = 0 ∧ StrictMono (x i) ∧ ∀ j, x i j < 1

/-- All segments between two of the points. -/
def chords {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) : Set (Set (ℝ × ℝ)) :=
  {c | ∃ p q, p ≠ q ∧ c = segment ℝ (point x p) (point x q)}

/-- No point inside the square lies on three different chords. -/
def General {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ∀ c ∈ chords x, ∀ d ∈ chords x, ∀ e ∈ chords x,
    z ∈ c → z ∈ d → z ∈ e → c = d ∨ c = e ∨ d = e

/-- The number of regions: the connected components of the square without the chords. -/
noncomputable def regions {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) : ℕ :=
  Nat.card (ConnectedComponents ↥((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \ ⋃₀ chords x))

/-- General placements exist, and all of them give the conjectured number of regions. -/
theorem main : ∀ n : ℕ,
    (∃ x : Fin 4 → Fin (n + 1) → ℝ, Placement x ∧ General x) ∧
    ∀ x : Fin 4 → Fin (n + 1) → ℝ, Placement x → General x →
      (regions x : ℚ) = 17 / 2 * n ^ 4 + 19 * n ^ 3 + 43 / 2 * n ^ 2 + 14 * n + 4 := by
  sorry

end OMA.S_oeis_a367121_c2
