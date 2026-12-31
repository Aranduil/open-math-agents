-- corrects: mo-59485
import Mathlib

/-!
An iterated-logarithm strengthening of Lang's approximation conjecture.
Source: https://mathoverflow.net/questions/59485
Credit: @LordMike
Formalization: AI-generated

We state the first strengthening in the post for positive ε. The source also
asks for references, considers a third logarithm and further iterations,
and discusses ε = 0 separately. We use reduced fractions and require q ≥ 3
so that log (log q) is positive.
-/

namespace OMA.S_mo_59485_c2

theorem main : ∀ α : ℝ, IsAlgebraic ℤ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 3 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den *
        (Real.log (Real.log r.den)) ^ (1 + ε))}.Finite := by
  sorry

end OMA.S_mo_59485_c2
