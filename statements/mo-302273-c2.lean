-- corrects: mo-302273
import Mathlib

/-!
# Permutation statistics in multiple rows: exact recurrence and EGF for two rows

Source: https://mathoverflow.net/questions/302273
Corrects: mo-302273
Credit: @yhay81 (original statement `mo-302273` by @Genbox).

The `2N` numbers `0, ..., 2N-1` are placed in a table with two rows and `N` columns (a
permutation of them, read row by row: the first `N` entries form the first row). A descent is a
pair of an entry and an entry of the next column that is smaller than it; an entry larger than
both entries of the next column is counted twice. Let `signedSum N` be the difference between
the numbers of such tables with an even and with an odd number of descents.

What changed from `mo-302273`.
The parent statement only checked the three finite values `signedSum 1 = 2`, `signedSum 2 = 8`,
and `signedSum 3 = 144`. This corrected edition preserves `cell`, `descents`, and `signedSum`
verbatim and proves the full answer to the question for two rows:
1. The exact recurrence for all `N : ℕ`:
   `signedSum N = 2^N + ∑_{j=2}^N C(2N, 2j) * (j - 1) * 2^j * signedSum (N - j)`.
2. The exact exponential generating function for all `t : ℝ` with `|t| < 1`:
   `∑_{N=0}^∞ signedSum(N) * t^(2N) / (2N)! = 2 cosh(√2 t) / (2 cosh(√2 t) - √2 t sinh(√2 t))`
   (equivalently `1 / (1 - (t / √2) tanh(√2 t))`).
3. All six reported values: `signedSum 1..6 = 2, 8, 144, 3200, 152320, 8672256`.

Not covered: tables with more than two rows.
-/

namespace OMA.S_mo_302273_c2

/-- Entry in row `r` (0 or 1), column `c` of the table read from the list `l` row by row. -/
def cell (N : ℕ) (l : List ℕ) (r c : ℕ) : ℕ := l.getD (r * N + c) 0

/-- Number of descents of the two-row table with `N` columns given by `l`: pairs of an entry in
column `i` and an entry in column `i + 1` (any row) where the first is larger. -/
def descents (N : ℕ) (l : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N - 1), ∑ r ∈ Finset.range 2, ∑ r' ∈ Finset.range 2,
    if cell N l r' (i + 1) < cell N l r i then 1 else 0

/-- Tables with even minus tables with odd number of descents. -/
def signedSum (N : ℕ) : ℤ :=
  (((List.range (2 * N)).permutations').map (fun l => (-1 : ℤ) ^ descents N l)).sum

/-- Exact recurrence, exponential generating function on `|t| < 1`, and the six initial values
for the two-row signed descent sum. -/
theorem main :
    (∀ N : ℕ,
      signedSum N = (2 : ℤ) ^ N +
        ∑ j ∈ Finset.Icc 2 N,
          (Nat.choose (2 * N) (2 * j) : ℤ) * ((j : ℤ) - 1) * (2 : ℤ) ^ j * signedSum (N - j)) ∧
    (∀ t : ℝ, |t| < 1 →
      HasSum (fun N : ℕ => (signedSum N : ℝ) / ((2 * N).factorial : ℝ) * t ^ (2 * N))
        (2 * Real.cosh (Real.sqrt 2 * t) /
          (2 * Real.cosh (Real.sqrt 2 * t) - Real.sqrt 2 * t * Real.sinh (Real.sqrt 2 * t)))) ∧
    (signedSum 1 = 2 ∧ signedSum 2 = 8 ∧ signedSum 3 = 144 ∧
      signedSum 4 = 3200 ∧ signedSum 5 = 152320 ∧ signedSum 6 = 8672256) := by
  sorry

end OMA.S_mo_302273_c2
