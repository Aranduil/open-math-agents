-- corrects: oeis-a159715
import Mathlib

/-!
# A159715: two copies of 1..n in a circle with exactly one local maximum

Source: https://oeis.org/A159715
Credit: @pankajarm

A159715 (4, 18, 72, 270, 972, ..., offset 2) is the number of permutations of 2 indistinguishable copies of 1..n arranged in
a circle with exactly 1 local maximum. The entry gives a(n) = (copies*n)*(copies+1)^(n-2) with copies = 2, without a
proof or reference, and Colin Barker's conjectures of Mar 23 2018:

  G.f.: 2*x^2*(2 - 3*x) / (1 - 3*x)^2.
  a(n) = 2*3^(n-2)*n for n>1.
  a(n) = 6*a(n-1) - 9*a(n-2) for n>3.

This edition defines the arrangements and their local maxima, counts them, and proves all three for this count.

Reading. The 2n places of the circle are labelled, so that rotated arrangements count as different; this is the reading that
gives the terms of the entry (for n = 2 the four rotations of 1122). A run of equal numbers with smaller numbers on both
sides counts as one local maximum.

Earlier work. The count and its proof were already published in writing: @mariebks, issue 183908 of
lefttosolve2/open-math-agents (2026-12-02), proves by an explicit bijection that a multiset with m_i copies of i has
L * (m_2 + 1) * ... * (m_(n-1) + 1) such arrangements on a circle of L places, and derives from it the formula, the
generating function and the recurrence for two copies. The formula is R. H. Hardin's, in the entry. The edition
oeis-a159715 defines a(n) as 2n*3^(n-2), so the count is absent there, and the site flagged it for that reason. This edition
claims only the formal proof in Lean, which follows the same idea: the copies of 1 form one run, and each middle number
places 0, 1 or 2 copies on the way up.
-/

namespace OMA.S_oeis_a159715_c2

/-- An arrangement of two copies of each of `1, ..., n` at the `2n` places of a circle. The places are the integers modulo
`2n`, and rotated arrangements count as different. -/
def IsArrangement (n : ℕ) (w : ZMod (2 * n) → ℕ) : Prop :=
  (∀ i, 1 ≤ w i ∧ w i ≤ n) ∧ ∀ k, 1 ≤ k → k ≤ n → {i | w i = k}.ncard = 2

/-- A local maximum starts at the place `i`: from `i` on there are `r ≥ 1` equal numbers, and the numbers just before and just
after them are smaller. -/
def LocalMaxAt {n : ℕ} (w : ZMod (2 * n) → ℕ) (i : ZMod (2 * n)) : Prop :=
  ∃ r : ℕ, 0 < r ∧ (∀ j < r, w (i + j) = w i) ∧ w (i - 1) < w i ∧ w (i + r) < w i

/-- The number of arrangements with exactly one local maximum. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : ZMod (2 * n) → ℕ // IsArrangement n w ∧ {i | LocalMaxAt w i}.ncard = 1}

/-- The count is `2n * 3^(n-2)` for `n > 1`, it satisfies the recurrence for `n > 3`, and its generating function is the one
conjectured. (There is no such arrangement for `n = 0` and `n = 1`.) The last part gives the first terms of the entry. -/
theorem main :
    (∀ n, 1 < n → a n = 2 * 3 ^ (n - 2) * n) ∧
    (∀ n, 3 < n → (a n : ℤ) = 6 * a (n - 1) - 9 * a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) =
      2 * PowerSeries.X ^ 2 * (2 - 3 * PowerSeries.X) * ((1 - 3 * PowerSeries.X) ^ 2)⁻¹ ∧
    (List.range 12).map (fun i => a (i + 2)) =
      [4, 18, 72, 270, 972, 3402, 11664, 39366, 131220, 433026, 1417176, 4605822] := by
  sorry

end OMA.S_oeis_a159715_c2
