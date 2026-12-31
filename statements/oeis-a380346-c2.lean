-- corrects: oeis-a380346
import Mathlib

/-!
# A380346: the number of coronas of a hexagon by lozenges

Source: https://oeis.org/A380346
Credit: @pankajarm

A380346 (Craig Knecht, 2025-01-22) is the "number of corona for a hexagon of edge n with diamonds of side 1", offset 0, with the
values 18, 198, 1298, 5778, .... Its formula line is

  a(n) = n^6 + 6*n^5 + 21*n^4 + 44*n^3 + 60*n^2 + 48*n + 18 (conjectured).

Correction. The edition oeis-a380346 defines a(n) as this polynomial, so its theorem says that the polynomial equals itself and no
corona occurs in it. Here a(n) is the number of coronas, and the theorem is the conjectured formula.

The definitions. Points of the triangular lattice are given by two integer coordinates along two unit vectors at an angle of 60
degrees. Every pair (x, y) belongs to two unit triangles, `(x, y, true)` with the vertices (x, y), (x + 1, y), (x, y + 1) and
`(x, y, false)` with the vertices (x + 1, y), (x, y + 1), (x + 1, y + 1). The regular hexagon of edge n with centre 0 consists of
the points with |x|, |y|, |x + y| ≤ n; for n = 0 it is a single point. A lozenge is a pair of unit triangles with a common edge,
that is, with exactly two common vertices. A corona is a set of lozenges that lie outside the hexagon and do not overlap, such
that every lozenge touches the hexagon, in an edge or in a point, and every unit triangle outside the hexagon that touches it is
covered. So the hexagon is completely surrounded, and no lozenge is superfluous. A count by computer from these definitions gives
18, 198, 1298, 5778 for n = 0, 1, 2, 3, the first four values of the entry.

Earlier work. The formula is not new. Craig Knecht, Feihu Liu and Guoce Xin proved it in "Enumeration of Corona for Lozenge
Tilings", arXiv 2504.19269, 27 April 2025, Theorem 1.1, with a weighted adjacency matrix, and they also give the numbers of
coronas with 6n + 3, 6n + 4, 6n + 5 and 6n + 6 lozenges: 2, 9(n + 1)^2, 6(n + 1)^4 and (n + 1)^6. Walter Trump proved a formula
for every convex hexagon of the lattice in "Number N_LC of Lozenge Coronae Around an Arbitrary Convex Hexagon on a Triagonal
Grid", 2 May 2025, a note linked from the entry. This edition claims only the formal proof in Lean, for the regular hexagon and
the total number.
-/

namespace OMA.S_oeis_a380346_c2

/-- A unit triangle of the triangular lattice. -/
abbrev Tri := ℤ × ℤ × Bool

/-- The three vertices of a unit triangle. -/
def verts : Tri → Finset (ℤ × ℤ)
  | (x, y, true) => {(x, y), (x + 1, y), (x, y + 1)}
  | (x, y, false) => {(x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- The lattice points of the regular hexagon of edge `n` with centre `0`. -/
def InHexagon (n : ℕ) (v : ℤ × ℤ) : Prop := |v.1| ≤ n ∧ |v.2| ≤ n ∧ |v.1 + v.2| ≤ n

/-- The unit triangle is a part of the hexagon. -/
def Inside (n : ℕ) (t : Tri) : Prop := ∀ v ∈ verts t, InHexagon n v

/-- The unit triangle has at least a point in common with the hexagon. -/
def Touches (n : ℕ) (t : Tri) : Prop := ∃ v ∈ verts t, InHexagon n v

/-- A lozenge: two unit triangles with a common edge. -/
def IsLozenge (l : Finset Tri) : Prop := ∃ t u : Tri, l = {t, u} ∧ (verts t ∩ verts u).card = 2

/-- A set of lozenges that surrounds the hexagon of edge `n`, without overlaps and without superfluous lozenges. -/
structure IsCorona (n : ℕ) (c : Set (Finset Tri)) : Prop where
  lozenge : ∀ l ∈ c, IsLozenge l
  outside : ∀ l ∈ c, ∀ t ∈ l, ¬ Inside n t
  disjoint : ∀ l ∈ c, ∀ m ∈ c, l ≠ m → Disjoint l m
  touching : ∀ l ∈ c, ∃ t ∈ l, Touches n t
  surrounding : ∀ t : Tri, Touches n t → ¬ Inside n t → ∃ l ∈ c, t ∈ l

/-- The number of coronas of the hexagon of edge `n`. -/
noncomputable def a (n : ℕ) : ℕ := {c : Set (Finset Tri) | IsCorona n c}.ncard

/-- The conjectured formula of A380346. -/
theorem main : ∀ n : ℕ,
    a n = n ^ 6 + 6 * n ^ 5 + 21 * n ^ 4 + 44 * n ^ 3 + 60 * n ^ 2 + 48 * n + 18 := by
  sorry

end OMA.S_oeis_a380346_c2
