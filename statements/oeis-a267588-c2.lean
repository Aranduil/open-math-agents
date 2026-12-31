-- corrects: oeis-a267588
import Mathlib

/-!
# OEIS A267588 — Rule 169, middle column read in base 10

Source https://oeis.org/A267588, formula section (Colin Barker) and
Mathematica program (Robert Price). The original formalization by alkrssve
supplies the definitions unchanged. The first homogeneous coefficient
after the numerator of degree 5 has index 6. This edition corrects the
recurrence range and keeps the original generating function.

See https://lefttosolve.com/p/oeis-a267588 and the prior corrections
in https://github.com/lefttosolve2/open-math-agents/issues/146945 and
https://github.com/lefttosolve2/open-math-agents/issues/222778.
-/

namespace OMA.S_oeis_a267588_c2

open PowerSeries

/-- Wolfram's numbering of elementary cellular automata: the new value of a cell is bit
`4l + 2c + r` of the rule number, where `l`, `c`, `r` are the old values of the cell to its left,
the cell itself and the cell to its right. Here the rule number is 169. -/
def rule (l c r : Bool) : Bool := Nat.testBit 169 (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Row `n` of Rule 169 on the whole line, started from a single ON cell at position 0. -/
def row : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule (row n (i - 1)) (row n i) (row n (i + 1))

/-- A267588(n): the middle cells of rows `0..n` read in base 10, row 0 most significant. -/
def a (n : ℕ) : ℕ := ∑ t ∈ Finset.range (n + 1), if row t 0 then 10 ^ (n - t) else 0

theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 11 * a (n - 1) - 10 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X)) = 1 - X + X ^ 2 - X ^ 3 + X ^ 5 := by
  sorry

end OMA.S_oeis_a267588_c2
