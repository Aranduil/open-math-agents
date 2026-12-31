-- corrects: oeis-a298023
import Mathlib

/-!
# A298023. Balls about a trivalent node of the dual elongated triangular tiling

Source: https://oeis.org/A298023 and https://oeis.org/A298022
Parent: statements/oeis-a298023.lean (submitted by @etaubman).
Credit: @yhay81 (correcting `oeis-a298023`).

The primal tiling consists of alternating horizontal bands of squares and
triangles. A square in band j lies between an up-triangle in band j and a
down-triangle in band j-1. The two orientations alternate across each
triangle band. Index i runs along a band. The vertices of the dual are these
faces, with an edge across each shared side. Both trivalent orientations give
isomorphic rooted graphs by a half-turn. A298023 counts the vertices in the
closed ball, the partial sum of the coordination sequence A298022.

## What changed relative to `oeis-a298023`

The parent statement was flagged in `content/open_review.json` (2026-11-28) because
Colin Barker's printed recurrence `a n = 2*a (n-1) - a (n-2) + a (n-3) - 2*a (n-4) + a (n-5)`
was stated for `5 < n`, whereas the numerator `1 + 2*X + 4*X^2 + 4*X^3 + 3*X^4 + 2*X^5 - 2*X^8`
has degree 8, causing the recurrence to fail at `n = 8` (and hold for all `8 < n`).

This corrected edition preserves `Face`, `neighbors`, `ball`, and `a` verbatim from
`oeis-a298023` and changes only the recurrence threshold from `5 < n` to `8 < n`.
-/

namespace OMA.S_oeis_a298023_c2

inductive Face where
  | square (j i : ℤ)
  | up (j i : ℤ)
  | down (j i : ℤ)
  deriving DecidableEq

open Face

def neighbors : Face → Finset Face
  | square j i => {square j (i-1), square j (i+1), up j i, down (j-1) i}
  | up j i => {square j i, down j i, down j (i-1)}
  | down j i => {square (j+1) i, up j i, up j (i+1)}

def ball : ℕ → Finset Face
  | 0 => {up 0 0}
  | n+1 => let s := ball n; s ∪ s.biUnion neighbors

def a (n : ℕ) : ℤ := (ball n).card

def conjecture : Prop :=
  let A : PowerSeries ℤ := PowerSeries.mk a
  let X : PowerSeries ℤ := PowerSeries.X
  A * ((1-X)^3 * (1+X+X^2)) = 1+2*X+4*X^2+4*X^3+3*X^4+2*X^5-2*X^8 ∧
  ∀ n : ℕ, 8 < n → a n = 2*a (n-1) - a (n-2) + a (n-3) - 2*a (n-4) + a (n-5)

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a298023_c2
