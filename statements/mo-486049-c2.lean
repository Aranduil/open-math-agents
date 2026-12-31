-- corrects: mo-486049
import Mathlib

/-!
# Number of ways to reverse an order by adjacent swaps with single crossings (all J)

Source: https://mathoverflow.net/questions/486049
Parent formalization: `mo-486049` by @zarnab222-dev.

The question asks how many ways there are to reverse the ordering of `J` things by
repeatedly swapping an adjacent pair, where once a pair has been reversed it may not be
reversed again (equivalently, the number of reduced expressions for the longest permutation
`w_0` in `S_J`).

What changed relative to `mo-486049`:
- The parent edition checked Stanley's staircase formula
  `N(J) * ∏_{i < J - 1} (2i + 1)^(J - 1 - i) = (J(J - 1)/2)!`
  only for `1 ≤ J ≤ 5` (by `decide`).
- This corrected edition removes the upper bound `J ≤ 5` and states the formula for all
  `J ≥ 1`.

Conventions:
- `swapAt`, `ascents`, and `ways` are kept verbatim from `mo-486049`.

Not covered: the closed-form product formula gives `N(J)` implicitly via multiplication
to avoid natural-number division rounding.

Credit: @yhay81
-/

namespace OMA.S_mo_486049_c2

/-- Swap the entries at positions `i` and `i+1`. -/
def swapAt (l : List ℕ) (i : ℕ) : List ℕ :=
  (l.set i (l.getD (i + 1) 0)).set (i + 1) (l.getD i 0)

/-- Positions `i` whose adjacent pair `(l[i], l[i+1])` is still in original (ascending) order. -/
def ascents (l : List ℕ) : List ℕ :=
  (List.range (l.length - 1)).filter (fun i => decide (l.getD i 0 < l.getD (i + 1) 0))

/-- Number of complete move sequences from `l` with at most `f` moves. -/
def ways : ℕ → List ℕ → ℕ
  | 0, l => if ascents l = [] then 1 else 0
  | f + 1, l =>
    if ascents l = [] then 1 else ((ascents l).map (fun i => ways f (swapAt l i))).sum

theorem main : ∀ J : ℕ, 1 ≤ J →
    ways (J * J) (List.range J) * ∏ i ∈ Finset.range (J - 1), (2 * i + 1) ^ (J - 1 - i) =
      Nat.factorial (J * (J - 1) / 2) := by
  sorry

end OMA.S_mo_486049_c2
