-- corrects: mo-378880
import Mathlib

/-!
# What are midway sections of simplices? (corrected edition)

Source: https://mathoverflow.net/questions/378880
Credit: corrected version by @pankajarm (former edition stated by @zarnab222-dev, proved by @cdev9).

The question. `P_n` is the section of the simplex in `ℝ^(n+1)` with the `n + 2` vertices
`(-1, ..., -1 (i times), 1, ..., 1 (n + 1 - i times))`, `i = 0, ..., n + 1`, by the midway
hyperplane `x_0 + ... + x_n = 0`. The source says that `P_n` is the convex hull of the points
`(-1, ..., -1 (i times), r, ..., r, 1, ..., 1 (j times))` with `0 ≤ i, j ≤ n/2` and
`r = (i - j) / (n + 1 - i - j)`, and for odd `n` one more point with `i = j = (n + 1)/2`. It
reports experiments that suggest that `P_(2m+1)` is a pyramid whose apex is that extra point
and whose base is the facet spanned by the other points, and says: whether this facet is
combinatorially equivalent to `P_(2m)` I don't know. It asks for a nicer description, for a
tidier realization of the same combinatorial type, for the numbers of faces and for the dual
polytope. Its update says: one checks (with Sage) that `P_(2m)` is in fact the Cartesian square
of an `m`-simplex; how to prove this?

The answer stated here, for every `m` and `n`:

1. `P_(2m)` is combinatorially equivalent to the Cartesian square `Δ^m × Δ^m` of an
   `m`-simplex.
2. `P_(2m+1)` is a pyramid: it is the convex hull of the extra point and of `base m`, the convex
   hull of the other listed points; `base m` is a face of `P_(2m+1)`; the extra point does not
   lie in the affine span of `base m`; and `base m` is combinatorially equivalent to `P_(2m)`.
3. `P_n` is the convex hull of the points listed in the source.

So the tidier realization is `Δ^m × Δ^m` for `n = 2m` and the pyramid over it for `n = 2m + 1`.
The numbers of faces and the dual polytope are those of this product and of the pyramid over
it; they follow from 1 and 2 but are not stated as separate formulas here.

Conventions.
* Points of `ℝ^(n+1)` are functions `Fin (n + 1) → ℝ`. The simplex is the convex hull of its
  vertices, and `P n` is its intersection with the hyperplane.
* A face of a convex set `K` is a convex subset `F` that is extreme in `K`: if a point of `F`
  lies in the open segment between two points of `K`, both points lie in `F`. The empty set
  and `K` count as faces. For a polytope these are its faces in the usual sense.
* Two convex sets are combinatorially equivalent when their sets of faces, ordered by
  inclusion, are isomorphic as ordered sets.
* `Δ^m` is the standard simplex in `Fin (m + 1) → ℝ` (nonnegative coordinates of sum 1).
* In `pt n i j` the first `i` coordinates are `-1`, the last `j` are `1` and the others are
  `(i - j) / (n + 1 - i - j)`. For `i = j = (n + 1)/2` there are no other coordinates.

Earlier work. The page has one answer, by Moritz Firsching, not accepted: it lists the face
numbers of `P_1, ..., P_15` computed with Sage and checks with Sage, for odd `n` up to 23,
that `P_n` is combinatorially a pyramid over `P_(n-1)`. In the comments the asker reports the
Sage check that `P_(2n)` is combinatorially the square of the `n`-simplex for `n < 14`, and
writes that it only remains to prove it; a later comment of the asker gives the face numbers
of `P_(2m)` as coefficients of a polynomial, and the last one sketches an idea through joins and
homotopy pushouts. No proof is on the page. The post says that it is a crosspost of Math
StackExchange question 3907041; that page could not be opened and was not read. That a hyperplane section of a simplex that passes
through no vertex is a product of two simplices is a standard fact about polytopes; the
proof here does not follow a particular reference.

What changed. The former edition stated only the example `n = 2` of the source: `P_2` is the
convex hull of four given points.
-/

namespace OMA.S_mo_378880_c2

/-- The vertices of the simplex: the first `i` coordinates are `-1`, the others are `1`. -/
def vert (n : ℕ) (i : Fin (n + 2)) : Fin (n + 1) → ℝ :=
  fun k => if (k : ℕ) < (i : ℕ) then -1 else 1

/-- The midway section `P_n`. -/
def P (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ (Set.range (vert n)) ∩ {x | ∑ k, x k = 0}

/-- The point `(-1, ..., -1 (i times), r, ..., r, 1, ..., 1 (j times))` of the source, with
`r = (i - j) / (n + 1 - i - j)`. -/
noncomputable def pt (n i j : ℕ) : Fin (n + 1) → ℝ := fun k =>
  if (k : ℕ) < i then -1
  else if (k : ℕ) < n + 1 - j then ((i : ℝ) - j) / ((n : ℝ) + 1 - i - j)
  else 1

/-- `F` is a face of the convex set `K`: a convex extreme subset. -/
def IsFace {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ K F

/-- Combinatorial equivalence: the faces, ordered by inclusion, form isomorphic ordered sets. -/
def CombEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (K : Set E) (L : Set E') : Prop :=
  Nonempty ({F : Set E // IsFace K F} ≃o {G : Set E' // IsFace L G})

/-- For `n = 2m + 1`: the convex hull of the listed points other than the extra one. -/
def base (m : ℕ) : Set (Fin (2 * m + 1 + 1) → ℝ) :=
  convexHull ℝ {x | ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ x = pt (2 * m + 1) i j}

theorem main :
    (∀ m : ℕ, CombEquiv (P (2 * m))
      (stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1)))) ∧
    (∀ m : ℕ,
      P (2 * m + 1) = convexHull ℝ (insert (pt (2 * m + 1) (m + 1) (m + 1)) (base m)) ∧
      IsFace (P (2 * m + 1)) (base m) ∧
      pt (2 * m + 1) (m + 1) (m + 1) ∉ affineSpan ℝ (base m) ∧
      CombEquiv (base m) (P (2 * m))) ∧
    (∀ n : ℕ, P n = convexHull ℝ
      {x | ∃ i j : ℕ, (2 * i ≤ n ∧ 2 * j ≤ n ∨ 2 * i = n + 1 ∧ 2 * j = n + 1) ∧
        x = pt n i j}) := by
  sorry

end OMA.S_mo_378880_c2
