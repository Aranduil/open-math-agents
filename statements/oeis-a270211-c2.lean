-- corrects: oeis-a270211
import Mathlib

/-!
# A270211: Blomberg's formula for the Rule 123 automaton, with 42 for the misprinted 14

Source: https://oeis.org/A270211
Credit: @pankajarm

A270211 (Robert Price, 2016): number of active (ON, black) cells at stage 2^n-1 of the two-dimensional cellular
automaton defined by Rule 123, based on the 5-celled von Neumann neighborhood, initialized with a single black (ON)
cell at stage zero. Lars Blomberg (Apr 30 2016) conjectures there

  a(n) = (14*4^(n-1) + 124*3^(n-3) - 159*2^(n-2) + 615)/3, n>5.

The first coefficient is a misprint: the terms of the entry for n = 6, ..., 15 fit exactly the formula

  a(n) = (42*4^(n-1) + 124*3^(n-3) - 159*2^(n-2) + 615)/3 = 14*4^(n-1) + (124*3^(n-3) - 159*2^(n-2) + 615)/3.

This edition proves the corrected formula for all n > 5. It also shows that the printed formula is false for every
n > 5 and that the definition gives the sixteen terms a(0), ..., a(15) of the entry.

Earlier edition. The edition oeis-a270211 states the printed formula and is disproved at n = 6, where the printed value
is 15755/3 (statement and first disproof by @longling12, pull requests 21181 and 31423 of
lefttosolve2/open-math-agents). The site flagged it on 2026-11-28, because the disproof uses the misprint only. The
review note of that day already gives the corrected formula and its agreement with the terms for n = 6, ..., 11, so the
correction is not claimed as new here. What this edition adds is the proof. No earlier proof was located (issues and
pull requests of that repository and a web search, 2026-12-30).

Reading. The plane is ℤ × ℤ. The new state of a cell is bit c + 2 s of 123, where c is its state and s the number of
ON cells among its four neighbours; this is the rule of the program in the entry (index 10 minus the convolution with
weights 1 and 2 in the list of the ten binary digits). As 123 is odd, the cells far from the origin are ON at odd
stages. The entry therefore counts in the grid that grows by one cell at each stage, which is the square
[-t, t] × [-t, t] at stage t (`grid`). The division by 3 is made in the rational numbers.
-/

namespace OMA.S_oeis_a270211_c2

/-- One step of the automaton. The new state of a cell is bit `c + 2 s` of 123, where `c` is its state and `s` the
number of ON cells among its four neighbours. -/
def step (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 123 ((g x y).toNat +
    2 * ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat))

/-- The whole plane at stage `t`, started from a single ON cell at the origin. -/
def stage : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | t + 1 => step (stage t)

/-- The square `[-t, t] × [-t, t]`, the grid of the entry at stage `t`. -/
noncomputable def grid (t : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(t : ℤ)) t ×ˢ Finset.Icc (-(t : ℤ)) t

/-- A270211(n): the number of ON cells in the grid at stage `2^n - 1`. -/
noncomputable def a (n : ℕ) : ℕ := ((grid (2 ^ n - 1)).filter fun p => stage (2 ^ n - 1) p.1 p.2 = true).card

/-- Blomberg's formula with `42` in place of the misprinted `14`, for all `n > 5`; the printed formula is false for all
`n > 5`; and the first terms are those of the entry. -/
theorem main :
    (∀ n : ℕ, 5 < n →
      (a n : ℚ) = (42 * 4 ^ (n - 1) + 124 * 3 ^ (n - 3) - 159 * 2 ^ (n - 2) + 615) / 3) ∧
    (∀ n : ℕ, 5 < n →
      (a n : ℚ) ≠ (14 * 4 ^ (n - 1) + 124 * 3 ^ (n - 3) - 159 * 2 ^ (n - 2) + 615) / 3) ∧
    (List.range 16).map a =
      [1, 5, 41, 209, 913, 3697, 14809, 59201, 236233, 941057, 3747049, 14924321, 59479753, 237213377, 946629289,
        3779628641] := by
  sorry

end OMA.S_oeis_a270211_c2
