-- corrects: oeis-a129759
import Mathlib

/-!
OEIS A129759, the sharp bound conjectured by Massias, Nicolas and Robin.
Source: https://oeis.org/A129759
Credit: @max-otc
-/

namespace OMA.S_oeis_a129759_c2

/-- Landau's function: the largest lcm of the parts of a partition of n. -/
def landau (n : ℕ) : ℕ := Finset.univ.sup (fun p : Nat.Partition n => p.parts.lcm)

/-- Largest prime factor of Landau's function (with value 1 when g(n) = 1). -/
def a (n : ℕ) : ℕ :=
  if landau n = 1 then 1 else (Nat.primeFactors (landau n)).sup id

/-- The coefficient uses the value a(215) = 43 and the natural logarithm. -/
theorem main :
    ∀ n : ℕ, 4 < n → (a n : ℝ) ≤
      ((43 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) *
        Real.sqrt ((n : ℝ) * Real.log n) := by
  sorry

end OMA.S_oeis_a129759_c2
