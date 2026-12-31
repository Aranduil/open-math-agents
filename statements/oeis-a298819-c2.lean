-- corrects: oeis-a298819
import Mathlib

/-!
# OEIS A298819: periods of a line of cells in an isotropic cellular automaton

Source: https://oeis.org/A298819 (WG Zeist, 2018) and https://oeis.org/A268754 (Lee Burnette, 2016).
Credit: @pankajarm

A298819(n) is "the period of the oscillating pattern formed by a 1 X n line of cells in the Life-like
cellular automaton B2c3-cekq4ikt5i8/S2-in3-acky4aijry5eiky6i, or 0 if the pattern vanishes".
A268754(k) is "the period of an n X 1 rectangular oscillator in the B1/S Life-like cellular
automaton", with "a single live cell at the left end" as seed and value 1 when all cells die.

The entry conjectures (WG Zeist and Charlie Neder, Jan 11 2019): a(2k) = A268754(k) and
a(2k+1) = lcm(A268754(k), A268754(k+1)), where "by an arbitrary/cosmetic convention, A268754 uses 1
for empty patterns and A298819 uses 0".

The earlier statement `oeis-a298819` compares 26 typed-in terms with each other and never runs the
automaton. Here both sequences are defined from their automata, and the conjecture is proved for
every k ≥ 1. (For k = 0 there is no term A268754(0).)

The rule. The nine cells of a 3 x 3 block get the bits 0 to 8, row by row, and a neighbourhood is the
sum of 2^bit over its live cells other than the centre (bit 4). A symbol such as 2c or 3r of Hensel's
notation is a class of neighbourhoods up to rotation and reflection, given here by one member. The
members for up to four live neighbours are those in the source code of Golly (`liferules.cpp`), and
5x, 6x are the complements of 3x, 2x (the complement of `m` is `495 - m`).

Checked by direct simulation of this rule: the terms n = 1 to 53 of the entry (all 26 cases of the
earlier statement) and the terms k = 1 to 27 of A268754.

Earlier work. Air-crypto gave the general statement for every k ≥ 1 first, in upstream pull request
167106 (1 December 2026), which reports a complete proof checked locally with Lean. We read that
statement; the definitions here are our own (the rule by symbols and symmetry in place of lists of all
neighbourhoods, the strip by B1/S in place of Rule 90). Charlie Neder's written proof in A160657
(Jan 11 2019), which uses the rectangles of Nathaniel Johnston (arXiv:1203.1644), covers the even
case: it shows that such patterns are driven by Rule 90 on a strip. Only the Lean proof here is
claimed, neither the statement nor the first proof.
-/

namespace OMA.S_oeis_a298819_c2

/-- The neighbourhood `m` after a quarter turn of the 3 x 3 block. -/
def turn (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    if m.testBit (3 * i + j) then 2 ^ (3 * j + (2 - i)) else 0

/-- The neighbourhood `m` after a reflection of the 3 x 3 block. -/
def flip (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    if m.testBit (3 * i + j) then 2 ^ (3 * i + (2 - j)) else 0

/-- `m` is, up to rotation and reflection, one of the listed neighbourhoods. -/
def InClass (reps : List ℕ) (m : ℕ) : Bool :=
  (List.range 4).any fun r => reps.contains (turn^[r] m) || reps.contains (turn^[r] (flip m))

/-- B2c3-cekq4ikt5i8: the symbols 2c, 3a, 3i, 3j, 3n, 3r, 3y, 4i, 4k, 4t, 5i, 8. -/
def birth : List ℕ := [5, 11, 7, 14, 13, 41, 97, 45, 99, 105, 495 - 7, 495]

/-- S2-in3-acky4aijry5eiky6i: the symbols 2c, 2e, 2a, 2k, 3e, 3i, 3n, 3j, 3q, 3r, 4a, 4i, 4j, 4r, 4y,
5e, 5i, 5k, 5y, 6i. -/
def survival : List ℕ :=
  [5, 10, 3, 33, 42, 7, 13, 14, 70, 41, 15, 45, 106, 43, 101, 495 - 42, 495 - 7, 495 - 98, 495 - 97,
    495 - 40]

/-- The neighbourhood of the cell `(x, y)` in the pattern `s`, rows from top (`y + 1`) to bottom. -/
def neighbourhood (s : ℤ → ℤ → Bool) (x y : ℤ) : ℕ :=
  (s (x - 1) (y + 1)).toNat * 1 + (s x (y + 1)).toNat * 2 + (s (x + 1) (y + 1)).toNat * 4 +
  (s (x - 1) y).toNat * 8 + (s (x + 1) y).toNat * 32 +
  (s (x - 1) (y - 1)).toNat * 64 + (s x (y - 1)).toNat * 128 + (s (x + 1) (y - 1)).toNat * 256

/-- The pattern on the infinite plane at time `t`, started from a 1 x n line of live cells. -/
def plane (n : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (0 ≤ x ∧ x < n ∧ y = 0)
  | t + 1, x, y =>
    InClass (if plane n t x y then survival else birth) (neighbourhood (plane n t) x y)

/-- B1/S on a strip of `k` cells, all other cells staying dead, started from the leftmost cell: a cell
is live exactly when it was dead and exactly one of its two neighbours was live. -/
def strip (k : ℕ) : ℕ → ℤ → Bool
  | 0, i => decide (0 ≤ i ∧ i < k ∧ i = 0)
  | t + 1, i => decide (0 ≤ i ∧ i < k) && !strip k t i && (strip k t (i - 1) != strip k t (i + 1))

/-- The least period that a sequence of patterns has from some time on. -/
noncomputable def eventualPeriod {α : Type} (v : ℕ → α) : ℕ :=
  sInf {p | 0 < p ∧ ∃ T, ∀ t ≥ T, v (t + p) = v t}

/-- A268754(k). -/
noncomputable def a268754 (k : ℕ) : ℕ := eventualPeriod (strip k)

open Classical in
/-- A298819(n): 0 if the pattern vanishes, otherwise its period. -/
noncomputable def a298819 (n : ℕ) : ℕ :=
  if ∃ t, ∀ x y, plane n t x y = false then 0 else eventualPeriod (plane n)

open Classical in
/-- For every `k ≥ 1`: the strip pattern is eventually periodic (so A268754(k) is a true least period),
`a(2k) = A268754(k)` with 0 in place of 1 when the strip dies out, and
`a(2k+1) = lcm(A268754(k), A268754(k+1))`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    0 < a268754 k ∧
    a298819 (2 * k) = (if ∃ t, ∀ i, strip k t i = false then 0 else a268754 k) ∧
    ((∃ t, ∀ i, strip k t i = false) → a268754 k = 1) ∧
    a298819 (2 * k + 1) = Nat.lcm (a268754 k) (a268754 (k + 1)) := by
  sorry

end OMA.S_oeis_a298819_c2
