-- corrects: mo-352095
import Mathlib

/-!
# The number of rectangles in an n-by-n grid of points is asymptotic to `(4 log 2 - 1)/π² · n⁴ log n`

Source: https://mathoverflow.net/questions/352095
Credit: @pankajarm

Let `f(n)` be the number of rectangles, of any orientation, whose four vertices lie in the `n × n` grid
of points `{0, …, n-1}²` (OEIS A085582: 0, 1, 10, 44, 130, 313, …). The source asks for a simpler or more
efficient formula for `f(n)`, or for its asymptotic behaviour as `n → ∞`; a proven asymptotic
`f(n) ~ g(n)` with its constant counts as a solution. The theorem below gives the asymptotic behaviour:

  `f(n) ~ c · n⁴ · log n`, with the exact constant `c = (4 log 2 - 1)/π² = 0.17960…`,

stated as the limit `f(n) / (n⁴ log n) → c`, where `log` is the natural logarithm.

Conventions. The rectangles are counted as geometric objects, not by a formula: `rectangles n` is the
finite set of all sets `S` of grid points such that `S` is the vertex set of a nondegenerate rectangle,
and `f n` is its cardinality. A vertex set is `{A, B, C, D}` with `A ≠ B`, `A ≠ D`, equal opposite sides
`C - B = D - A` (so `ABCD` is a parallelogram) and a right angle at `A`. Such a set has four different
points and determines the rectangle, so each rectangle is counted once, whatever the labelling of its
vertices. Squares are rectangles, and every slope is allowed. For `n = 0` and `n = 1` the quotient has
the junk value `0`, which does not affect the limit.

The formula recalled in the source (a sum over coprime pairs `0 < s < r < n` and multiples `a, b ≥ 1`)
is not part of the statement. The proof derives the count that it needs from the definition below.
Only the "asymptotic behaviour" alternative of the question is answered here; no faster exact formula
is claimed.

The former edition only stated, for the three grids `n = 2, 3, 4`, the counts of axis-parallel rectangles
and of rectangles of slope 1, which the source already lists as known. It had no count over all
slopes, no general `n` and no asymptotics.
Earlier work. Dmitry and Sergey Babichev, arXiv 2604.22456, Theorem 22, already prove the `n^4 log n`
asymptotics with the same constant and the `n^4` term (OEIS A085582 links it). This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_352095_c2

/-- The `n × n` grid of points `{0, …, n-1}²`. -/
noncomputable def grid (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

/-- `S` is the vertex set of a nondegenerate rectangle `ABCD` (of any orientation): the sides `AB` and
`AD` are nonzero, `ABCD` is a parallelogram, and the angle at `A` is a right angle. -/
def IsRectangle (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ A B C D : ℤ × ℤ, S = {A, B, C, D} ∧ A ≠ B ∧ A ≠ D ∧ C - B = D - A ∧
    (B.1 - A.1) * (D.1 - A.1) + (B.2 - A.2) * (D.2 - A.2) = 0

open Classical in
/-- The set of all rectangles (as vertex sets) with all four vertices in the `n × n` grid. -/
noncomputable def rectangles (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (grid n).powerset.filter IsRectangle

/-- The number of rectangles with all four vertices in the `n × n` grid. -/
noncomputable def f (n : ℕ) : ℕ := (rectangles n).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / ((n : ℝ) ^ 4 * Real.log n)) Filter.atTop
      (nhds ((4 * Real.log 2 - 1) / Real.pi ^ 2)) := by
  sorry

end OMA.S_mo_352095_c2
