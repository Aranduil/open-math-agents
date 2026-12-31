-- corrects: oeis-a152127
import Mathlib

/-!
OEIS A152127. Weighted cousin-prime pairs.
Source: https://oeis.org/A152127
Credit: @prbuckley

Count a pair by its smaller prime p, including both endpoints in the sum.
Overlapping pairs contribute separately. The comparison counts pairs.
-/

namespace OMA.S_oeis_a152127_c2

open Filter

def pairSum (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (10 ^ n + 1)).filter (fun p => p.Prime ∧ (p + 4).Prime),
    (2 * p + 4)

def pairCount (y : ℕ) : ℕ :=
  ((Finset.range y).filter (fun p => p.Prime ∧ (p + 4).Prime)).card

theorem main :
    Tendsto (fun n : ℕ => ((pairSum n : ℝ) / 4) / (pairCount (10 ^ (2 * n)) : ℝ))
      atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a152127_c2
