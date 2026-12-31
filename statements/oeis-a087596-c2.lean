-- corrects: oeis-a087596
import Mathlib

/-!
OEIS A087596, infinitude of occupied decimal lengths.
Source: https://oeis.org/A087596
Credit: @max-otc

Each occupied length has a largest qualifying prime. The question is whether
infinitely many lengths occur, allowing gaps between them.
-/

namespace OMA.S_oeis_a087596_c2

/-- Concatenate absolute differences of adjacent decimal digits.
Both digit lists are little-endian. Leading zeros have no numerical effect. -/
def dd (k : ℕ) : ℕ :=
  Nat.ofDigits 10
    (List.zipWith (fun a b => if a ≤ b then b - a else a - b)
      (Nat.digits 10 k) (Nat.digits 10 k).tail)

theorem main :
    {n : ℕ | 2 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
      (dd p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a087596_c2
